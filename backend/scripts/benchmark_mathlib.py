"""Opt-in Linux Mathlib comparison with a real cold replay and fixed warm trials.

Only public pinned inputs are prepared. Every check uses the installed backend's
normal sandbox, hashing, kernel replay and resource limits. No replay/CAS metadata
is restored from another job. This is diagnostic tooling, never proof authority.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import resource
import selectors
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import ExitStack
from functools import wraps
from pathlib import Path
from typing import Any, Callable

from benchmark_resources import LinuxProcessTree

GIB = 1024**3
MIN_FREE = 10 * GIB
MAX_LOG_BYTES = 16 * 1024**2
MIN_WORKER_LEAN_MB = 12288
SOURCE_SHA = "9dcb85c6b95a7e4e85ead676ac93edca402bf07ae5225c7ff70e2e5c33fd0b82"
DEFAULT_WORKLOAD = "MathlibProofs"
HEAVY_WORKLOAD = "MathlibProofHeavy"
WORKLOADS: dict[str, tuple[str, tuple[str, ...]]] = {
    DEFAULT_WORKLOAD: (
        SOURCE_SHA,
        (
            "c_ring",
            "c_linarith",
            "c_normnum",
            "c_aesop",
            "c_ext",
            "c_positivity",
            "c_induction",
        ),
    ),
    HEAVY_WORKLOAD: (
        "b65bc83085d1c40691c3ee44f9e011039b33884952e2abe8626907428477b1c7",
        tuple(f"polynomial_{index:02}" for index in range(12)),
    ),
}
PHASES = ("baseline-before", "candidate-first", "baseline-after", "candidate-second")
QUALIFICATION_PHASES = (
    "heavy-sequential-1",
    "heavy-sequential-2",
    "heavy-concurrent-1",
    "heavy-concurrent-2",
)
HELPERS = ("ProjectRead.lean", "ProjectReport.lean", "ProjectReplay.lean")


def revision(value: str) -> str:
    """Require a pinned same-repository Git commit, not a branch or shell input."""
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("Benchmark revisions must be 40-character lowercase SHAs")
    return value


def private_directory(path: Path) -> None:
    """Create private scratch or reject a linked/shared existing directory."""
    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    info = path.stat(follow_symlinks=False)
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.getuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError(f"Not an owned private directory: {path}")


def write_json(path: Path, value: Any) -> None:
    """Replace one bounded diagnostic receipt after its parent is prepared."""
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def validate_verification(result: dict[str, Any]) -> None:
    """Require matching captured bytes without upgrading unknown provenance."""
    if result.get("inputs_match") is not True or result.get("status") != "unverified":
        raise ValueError("Expected matching bytes with unverified Lake provenance")


def worker_settings(host: dict[str, Any]) -> dict[str, Any]:
    """Reserve 4 GiB for Python/OS, then select two equal Lean allocation budgets."""
    memory, cpus = host.get("memory_bytes"), host.get("cpus")
    if type(memory) is not int or type(cpus) is not int:
        raise RuntimeError("Two-worker qualification needs known host capacity")
    budget = (memory // 1024**2 - 4096) // 2
    if budget < MIN_WORKER_LEAN_MB or cpus < 4:
        raise RuntimeError(
            "Full-Mathlib two-worker qualification needs at least 28 GiB RAM "
            "and 4 CPUs (12 GiB Lean budget each; a 32 GiB host is recommended)"
        )
    return {"lean_memory_mb": min(budget, 16384), "lean_thread_arguments": ["-j2"]}


def phase_environment(
    root: Path, phase: str, base: dict[str, str], settings: dict[str, Any] | None = None
) -> dict[str, str]:
    """Keep every worker's real temp/slot namespace private and disjoint."""
    if phase not in ("cold-baseline", *PHASES, *QUALIFICATION_PHASES):
        raise ValueError("Unknown benchmark phase")
    private_directory(root / "tmp")
    temporary = root / "tmp" / phase
    private_directory(temporary)
    environment = dict(base)
    environment.pop("GLITNIR_SERVER_TOKEN", None)
    environment.pop("GLITNIR_EXECUTION_BACKEND", None)
    environment["XDG_CACHE_HOME"] = str(root / "cache")
    for name in ("TMPDIR", "TMP", "TEMP"):
        environment[name] = str(temporary)
    if settings is not None:
        environment["GLITNIR_MEMORY_LIMIT_MB"] = str(settings["lean_memory_mb"])
        environment["GLITNIR_LEAN_THREADS"] = "2"
    return environment


def worker_command(
    python: Path,
    script: Path,
    root: Path,
    phase: str,
    mode: str,
    workload: str = DEFAULT_WORKLOAD,
) -> list[str]:
    """Select an installed runtime and explicit bounded worker phase/workload."""
    return [
        str(python),
        str(script),
        "--root",
        str(root),
        "--worker",
        mode,
        "--phase",
        phase,
        "--workload",
        workload,
    ]


def require_checked(result: dict[str, Any], workload: str = DEFAULT_WORKLOAD) -> None:
    """Require every declared own theorem exactly once with the pinned source."""
    digest, expected = WORKLOADS[workload]
    theorems = result.get("theorems", [])
    if (
        result.get("status") != "checked_snapshot"
        or result.get("source_sha256") != digest
        or not isinstance(theorems, list)
        or len(theorems) != len(expected)
        or any(
            not isinstance(item, dict)
            or item.get("status") != "checked"
            or not isinstance(item.get("name"), str)
            for item in theorems
        )
        or {item.get("name") for item in theorems} != set(expected)
    ):
        raise ValueError("The check did not independently verify every pinned theorem")


def validate_comparison(
    results: list[dict[str, Any]],
    reports: list[dict[str, Any]],
    *,
    allow_reader_change: bool = False,
    workload: str = DEFAULT_WORKLOAD,
) -> None:
    """Reject timing comparisons unless all four checks did equivalent work."""
    if len(results) != 4 or len(reports) != 4:
        raise ValueError("Four predeclared warm checks are required")
    for result in results:
        require_checked(result, workload)
        if set(result.get("helper_sha256", {})) != set(HELPERS):
            raise ValueError("Missing complete helper byte identities")
        if result.get("replay") != "imports cached":
            raise ValueError("A warm run did not use the exact import replay record")
    for field in ("input_map_identity", "snapshot_bytes", "settings"):
        if any(result.get(field) != results[0].get(field) for result in results):
            raise ValueError(f"Comparison changed {field}")
    for result in results:
        if result["helper_sha256"]["ProjectRead.lean"] != result.get(
            "reader_source_sha256"
        ):
            raise ValueError("The reader does not match its verified installed source")
    helpers = [
        {
            name: digest
            for name, digest in result["helper_sha256"].items()
            if not allow_reader_change or name != "ProjectRead.lean"
        }
        for result in results
    ]
    if any(value != helpers[0] for value in helpers):
        raise ValueError("Comparison changed protected helper bytes")
    if any(
        results[a]["helper_sha256"] != results[b]["helper_sha256"]
        for a, b in ((0, 2), (1, 3))
    ):
        raise ValueError("Helper bytes changed between a runtime's trials")
    if set(results[0].get("settings", {})) != {
        "lean_memory_mb",
        "lean_thread_arguments",
    }:
        raise ValueError("Missing resource settings")
    leases = [result.get("artifact_leases", []) for result in results]
    if not leases[0] or any(value != leases[0] for value in leases):
        raise ValueError("Warm artifact-store work changed")
    if any(lease["added_bytes"] != 0 for lease in leases[0]):
        raise ValueError("A warm artifact-store lease added data")
    if any(set(report) != {"reference", "candidate"} for report in reports):
        raise ValueError("Missing complete paired reports")
    if any(report != reports[0] for report in reports):
        raise ValueError("Complete normalized report output changed")


def normalized(value: dict[str, Any], root: Path) -> dict[str, Any]:
    """Normalize only closure locations; semantic strings remain byte-for-byte."""
    result = {}
    for role, report in value.items():
        copied = dict(report)
        copied["modules"] = [
            (
                [name, "<check>" + path[len(str(root)) :]]
                if path.startswith(str(root) + "/")
                else [name, path]
            )
            for name, path in report["modules"]
        ]
        result[role] = copied
    return result


def validate_reader_timings(value: dict[str, Any], elapsed: float) -> None:
    """Accept absent legacy diagnostics or bounded monotonic native durations."""
    if not value:
        return
    if (
        set(value) != {"main", "before_header", "header", "commands", "write"}
        or any(type(duration) is not int or duration < 0 for duration in value.values())
        or value["main"] != sum(v for k, v in value.items() if k != "main")
        or value["main"] > elapsed * 1e9 + 10_000_000
    ):
        raise ValueError("Invalid diagnostic reader durations")


def capacity(root: Path) -> dict[str, Any]:
    """Observe host capacity; refuse measurements below the existing disk floor."""
    free = shutil.disk_usage(root).free
    if free < MIN_FREE:
        raise RuntimeError(f"Stopped at {free} free bytes to preserve the 10 GiB floor")
    memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    available = None
    if sys.platform == "linux":
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                available = int(line.split()[1]) * 1024
    if available is not None and available < 512 * 1024**2:
        raise RuntimeError(
            f"Stopped at {available} available bytes to preserve memory headroom"
        )
    return {
        "free_bytes": free,
        "memory_bytes": memory,
        "cpus": os.cpu_count(),
        "available_memory_bytes": available,
    }


def stop_group(process: subprocess.Popen[bytes]) -> None:
    """Terminate only an owned command group and wait for its leader."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=10)
    except subprocess.TimeoutExpired:
        pass
    finally:
        # A reaped leader does not imply its descendants exited. Commands run in
        # a new session, so this group belongs only to this benchmark command.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait(timeout=5)


def scratch_inventory(
    root: Path, temporary: Path, original_descriptor: int
) -> dict[str, Any]:
    """Record post-reaping directories without sweeping or following root links."""
    remaining = None
    error = None
    relative = str(temporary.relative_to(root))
    try:
        descriptor = os.open(temporary, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            original = os.fstat(original_descriptor)
            opened = os.fstat(descriptor)
            if (opened.st_dev, opened.st_ino) != (original.st_dev, original.st_ino):
                raise OSError("Temporary root changed since worker launch")
            with os.scandir(descriptor) as entries:
                remaining = sorted(
                    entry.name
                    for entry in entries
                    if entry.is_dir(follow_symlinks=False) or entry.is_symlink()
                )
            current = temporary.stat(follow_symlinks=False)
            if (opened.st_dev, opened.st_ino) != (current.st_dev, current.st_ino):
                raise OSError("Temporary root changed during scratch inventory")
        finally:
            os.close(descriptor)
    except OSError as failure:
        remaining = None
        error = str(failure)
    return {"root": relative, "remaining_directories": remaining, "error": error}


def command(
    arguments: list[str],
    root: Path,
    log: Path,
    deadline: float,
    *,
    cwd: Path,
    environment: dict[str, str] | None = None,
    stop: threading.Event | None = None,
    origin: float | None = None,
    batch_tree: LinuxProcessTree | None = None,
    scratch_root: Path | None = None,
) -> None:
    """Bound preparation/check commands by elapsed time and remaining disk."""
    if scratch_root is not None and (
        environment is None
        or any(
            environment.get(name) != str(scratch_root)
            for name in ("TMPDIR", "TMP", "TEMP")
        )
    ):
        raise ValueError(
            "Scratch inventory must name the worker's actual temporary root"
        )
    started = time.monotonic()
    if stop is not None and stop.is_set():
        raise RuntimeError("Benchmark batch cancelled before launch")
    if origin is None:
        origin = started
    initial = capacity(root)
    minimum_free = initial["free_bytes"]
    minimum_available = initial.get("available_memory_bytes")
    written = 0
    print(f"::notice title=Mathlib benchmark::{log.stem}", flush=True)
    with ExitStack() as cleanup, log.open("wb") as output:
        scratch_descriptor = None
        if scratch_root is not None:
            scratch_root.relative_to(root)
            scratch_descriptor = os.open(
                scratch_root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
            )
            cleanup.callback(os.close, scratch_descriptor)
        process = subprocess.Popen(
            arguments,
            cwd=cwd,
            env=environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        launched = time.monotonic()
        tree = None
        succeeded = False
        try:
            if sys.platform == "linux":
                tree = LinuxProcessTree(process.pid)
            assert process.stdout is not None
            os.set_blocking(process.stdout.fileno(), False)
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                while True:
                    if stop is not None and stop.is_set():
                        raise RuntimeError("Benchmark batch cancelled")
                    host = capacity(root)
                    minimum_free = min(minimum_free, host["free_bytes"])
                    available = host.get("available_memory_bytes")
                    if available is not None:
                        minimum_available = (
                            available
                            if minimum_available is None
                            else min(minimum_available, available)
                        )
                    if time.monotonic() >= deadline:
                        raise RuntimeError("Benchmark command reached its deadline")
                    if tree is not None:
                        tree.sample()
                    if batch_tree is not None:
                        batch_tree.sample()
                    ready = selector.select(timeout=0.1)
                    for key, _ in ready:
                        data = os.read(key.fd, 65536)
                        if not data:
                            selector.unregister(key.fileobj)
                            continue
                        remaining = MAX_LOG_BYTES - written
                        output.write(data[:remaining])
                        written += min(len(data), remaining)
                        if len(data) > remaining:
                            raise RuntimeError("Benchmark command exceeded its log cap")
                    if process.poll() is not None and not ready:
                        break
            output.flush()
            if process.returncode:
                with log.open("rb") as failed:
                    failed.seek(max(0, log.stat().st_size - 6000))
                    tail = failed.read(6000).decode("utf-8", errors="replace")
                raise RuntimeError(f"Benchmark command failed: {arguments[0]}\n{tail}")
            succeeded = True
        finally:
            stop_group(process)
            if process.stdout is not None:
                process.stdout.close()
            reaped = time.monotonic()
            tree_result = None
            tree_error = None
            if tree is not None:
                try:
                    tree.sample(force=True)
                    tree_result = tree.summary()
                except (OSError, RuntimeError, ValueError) as error:
                    tree_error = str(error)
            post_reap_scratch = (
                scratch_inventory(root, scratch_root, scratch_descriptor)
                if scratch_root is not None and scratch_descriptor is not None
                else None
            )
            receipt = {
                "command": log.stem,
                "returncode": process.returncode,
                "wall_s": time.monotonic() - started,
                "min_free_bytes": minimum_free,
                "leader_reaped": process.poll() is not None,
                "log_bytes": written,
                "launch_offset_s": launched - origin,
                "reaped_offset_s": reaped - origin,
                "cancelled_by_batch": stop is not None and stop.is_set(),
                "process_tree": tree_result,
                "process_tree_error": tree_error,
                "post_reap_scratch": post_reap_scratch,
                "min_available_memory_bytes": minimum_available,
                "capacity_sample_scope": (
                    "successful samples; breach values are in the raised error"
                ),
            }
            write_json(log.with_suffix(".json"), receipt)
            if (root / "report").is_dir():
                write_json(root / "report" / (log.stem + "-command.json"), receipt)
            if (
                post_reap_scratch is not None
                and (
                    post_reap_scratch["error"] is not None
                    or post_reap_scratch["remaining_directories"] != []
                )
                and succeeded
            ):
                raise RuntimeError(
                    "Post-reaping scratch inventory failed; see command receipt"
                )
            if tree_error is not None:
                raise RuntimeError(f"Process measurement failed: {tree_error}")
            if tree_result and (
                tree_result["remaining_observed_descendants"]
                or tree_result["unresolved_observed_descendants"]
            ):
                raise RuntimeError(
                    "Observed command descendants are running or unknown"
                )


def run_batch(
    jobs: Sequence[tuple[str, list[str], dict[str, str] | None]],
    root: Path,
    deadline: float,
    *,
    cwd: Path,
    concurrent: bool,
) -> dict[str, Any]:
    """Measure two commands from launch through reaping; stop peers on failure."""
    if len(jobs) != 2 or len({name for name, _, _ in jobs}) != 2:
        raise ValueError("A batch requires two distinct command names")
    started = time.monotonic()
    stop = threading.Event()
    tree = LinuxProcessTree(os.getpid()) if sys.platform == "linux" else None
    completed = False
    failure = None
    mode = "concurrent" if concurrent else "sequential"

    def run(job: tuple[str, list[str], dict[str, str] | None]) -> None:
        name, arguments, environment = job
        command(
            arguments,
            root,
            root / f"logs/{name}.log",
            deadline,
            cwd=cwd,
            environment=environment,
            stop=stop,
            origin=started,
            batch_tree=tree,
            scratch_root=(
                root / "tmp" / name
                if environment is not None and "TMPDIR" in environment
                else None
            ),
        )

    try:
        if concurrent:
            with ThreadPoolExecutor(max_workers=2) as executor:
                try:
                    futures = [executor.submit(run, job) for job in jobs]
                    for future in as_completed(futures):
                        future.result()
                except BaseException:
                    # Set this before __exit__ waits for running peer commands.
                    stop.set()
                    raise
        else:
            for job in jobs:
                run(job)
        completed = True
    except BaseException as error:
        failure = f"{type(error).__name__}: {str(error)[-6000:]}"
        raise
    finally:
        metrics = None
        measurement_error = None
        try:
            if tree is not None:
                tree.sample(force=True)
                metrics = tree.summary()
        except (OSError, RuntimeError, ValueError) as error:
            completed = False
            measurement_error = str(error)
        cleanup_failed = bool(
            metrics
            and (
                metrics["remaining_observed_descendants"]
                or metrics["unresolved_observed_descendants"]
            )
        )
        if cleanup_failed:
            completed = False
            failure = "Observed batch descendants are running or unknown"
        receipts = []
        for name, _, _ in jobs:
            path = root / f"logs/{name}.json"
            if path.is_file():
                receipts.append(json.loads(path.read_text()))
        result = {
            "mode": mode,
            "status": "completed" if completed else "failed",
            "wall_s": time.monotonic() - started,
            "boundary": "before first launch through last command cleanup/reaping",
            "commands": receipts,
            "process_tree": metrics,
            "error": failure,
            "measurement_error": measurement_error,
        }
        write_json(root / f"report/{mode}-batch.json", result)
        if measurement_error is not None:
            raise RuntimeError(f"Batch measurement failed: {measurement_error}")
        if cleanup_failed:
            raise RuntimeError(failure)
    return result


def corpus(project: Path) -> dict[str, Any]:
    """Bind every phase to the saved notebook, manifests and package revisions."""
    for name, (digest, _theorems) in WORKLOADS.items():
        if (
            hashlib.sha256((project / (name + ".lean")).read_bytes()).hexdigest()
            != digest
        ):
            raise ValueError("A prepared benchmark notebook changed")
    manifest = json.loads((project / "lake-manifest.json").read_text())
    pins = {}
    for package in manifest["packages"]:
        name = package["name"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name):
            raise ValueError("Invalid fixture package name")
        location = project / ".lake/packages" / name
        head = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=location, text=True, timeout=30
        ).strip()
        dirty = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"],
            cwd=location,
            text=True,
            timeout=30,
        )
        if head != revision(package["rev"]) or dirty:
            raise ValueError(f"Prepared package changed: {name}")
        pins[name] = head
    return {
        "packages": pins,
        "files": {
            name: hashlib.sha256((project / name).read_bytes()).hexdigest()
            for name in (
                *(name + ".lean" for name in WORKLOADS),
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
            )
        },
    }


def observe(module: Any, name: str, spans: list[dict[str, Any]]) -> None:
    """Record coarse call spans, preserving the original return/raise behavior."""
    original: Callable[..., Any] = getattr(module, name)

    @wraps(original)
    def measured(*args: Any, **kwargs: Any) -> Any:
        started = time.monotonic()
        cpu = time.process_time()
        try:
            return original(*args, **kwargs)
        finally:
            spans.append(
                {
                    "name": name,
                    "wall_s": time.monotonic() - started,
                    "self_cpu_s": time.process_time() - cpu,
                }
            )

    setattr(module, name, measured)


def worker(
    root: Path, phase: str, verify: bool, workload: str = DEFAULT_WORKLOAD
) -> None:
    """Run one phase in the selected installed runtime, never an editable tree."""
    import glitnir
    from glitnir.lean import (
        artifact_store,
        checked_inputs,
        project_checking,
        replay_cache,
        scratch,
    )
    from glitnir.lean.awake import _SleepWatch
    from glitnir.lean.fingerprint import header_identity
    from glitnir.lean.limits import lean_thread_arguments, memory_limit_mb
    from glitnir.lean.project_inspection import _toolchain

    if not Path(glitnir.__file__).resolve().is_relative_to(Path(sys.prefix).resolve()):
        raise ValueError("Benchmark must use an installed wheel")
    project = root / "project"
    output = root / "results" / phase
    report = root / "report" / phase
    if replay_cache.cache_base() != root / "cache":
        raise ValueError("Benchmark requires its private XDG cache")
    expected_tmp = root / "tmp" / phase
    if (
        Path(os.environ.get("TMPDIR", "")) != expected_tmp
        or Path(tempfile.gettempdir()) != expected_tmp
    ):
        raise ValueError("Benchmark requires its private temporary root")
    private_directory(output)
    private_directory(report)
    source = project / (workload + ".lean")
    before = corpus(project)
    if verify:
        manifest = checked_inputs.load_manifest(output / source.name)
        if manifest is None:
            raise ValueError("Missing captured input map")
        saved = json.loads((report / "result.json").read_text())
        if checked_inputs.identity(manifest) != saved["input_map_identity"]:
            raise ValueError("The saved captured input map changed before verification")
        rows = []
        for _ in range(3):
            value = dict(
                checked_inputs.verify(
                    manifest, {"project": project, "toolchain": _toolchain()}
                )
            )
            validate_verification(value)
            rows.append(value)
        write_json(report / "verification.json", rows)
        if corpus(project) != before:
            raise ValueError("Corpus changed during input verification")
        return
    watch = _SleepWatch()
    native: list[dict[str, Any]] = []
    spans: list[dict[str, Any]] = []
    reports: dict[str, Any] = {}
    helper_sha: dict[str, str] = {}
    reader_timings: dict[str, Any] = {}
    manifests: list[Any] = []
    leases: list[dict[str, Any]] = []
    original_finish = artifact_store._finish

    def finish(*args: Any, **kwargs: Any) -> None:
        store = args[4]
        used = sorted(store.used)
        leases.append(
            {
                "used_count": len(used),
                "used_sha256": hashlib.sha256("\n".join(used).encode()).hexdigest(),
                "added_bytes": store.added,
            }
        )
        original_finish(*args, **kwargs)

    artifact_store._finish = finish
    original_run = project_checking.run_observer

    def run(toolchain: Path, arguments: list[str], **options: Any) -> str:
        program = (
            Path(arguments[arguments.index("--run") + 1])
            if "--run" in arguments
            else None
        )
        started = time.monotonic()
        cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        tree = LinuxProcessTree(os.getpid()) if sys.platform == "linux" else None
        previous_poll = options.get("on_poll")

        def poll() -> None:
            if previous_poll is not None:
                previous_poll()
            if tree is not None:
                tree.sample()

        options["on_poll"] = poll
        try:
            text = original_run(toolchain, arguments, **options)
            if program and program.name == "ProjectReport.lean":
                reports.update(
                    normalized(json.loads(text), Path(options["cwd"]).parent)
                )
            if program and program.name == "ProjectRead.lean":
                from glitnir.lean.observer import OUTPUT_BYTES
                from glitnir.lean.project import read_regular

                source_report = json.loads(
                    read_regular(Path(arguments[-1]), OUTPUT_BYTES)
                )
                reader_timings.update(source_report.get("timing_ns", {}))
                validate_reader_timings(reader_timings, time.monotonic() - started)
            return text
        finally:
            usage = resource.getrusage(resource.RUSAGE_CHILDREN)
            if tree is not None:
                tree.sample(force=True)
            native.append(
                {
                    "program": program.name if program else "compile",
                    "wall_s": time.monotonic() - started,
                    "waited_child_cpu_s": usage.ru_utime
                    + usage.ru_stime
                    - cpu.ru_utime
                    - cpu.ru_stime,
                    "waited_child_major_faults": usage.ru_majflt - cpu.ru_majflt,
                    "process_tree": tree.summary() if tree is not None else None,
                }
            )
            if program:
                helper_sha[program.name] = hashlib.sha256(
                    program.read_bytes()
                ).hexdigest()

    project_checking.run_observer = run
    for module, name in (
        (project_checking, "_report_root"),
        (project_checking, "replay_identity"),
        (checked_inputs, "record"),
        (scratch, "_remove"),
        (artifact_store, "_finish"),
    ):
        observe(module, name, spans)
    cancel = threading.Event()
    signal.signal(signal.SIGTERM, lambda *_: cancel.set())
    signal.signal(signal.SIGINT, lambda *_: cancel.set())
    text = source.read_text()

    def captured(snapshot: Any) -> None:
        manifests.append(
            checked_inputs.record(
                snapshot, source, header_identity(text), text=text, cancel=cancel
            )
        )

    cpu = time.process_time()
    started = time.monotonic()
    result: dict[str, Any] = dict(
        project_checking.check_project(
            source,
            expected_sha256=WORKLOADS[workload][0],
            observed_inputs=captured,
            cancel=cancel,
            progress=lambda message: print(message, flush=True),
        )
    )
    elapsed = time.monotonic() - started
    self_cpu = time.process_time() - cpu
    try:
        require_checked(result, workload)
    except ValueError:
        write_json(report / "failed.json", result)
        write_json(
            report / "failure-metrics.json",
            {
                "native": native,
                "spans": spans,
                "self_max_rss_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                * 1024,
                "max_waited_child_rss_bytes": resource.getrusage(
                    resource.RUSAGE_CHILDREN
                ).ru_maxrss
                * 1024,
            },
        )
        raise
    if len(manifests) != 1 or set(reports) != {"reference", "candidate"}:
        raise ValueError("Missing complete input/report evidence")
    manifest = manifests[0]
    (output / source.name).write_text(text)
    checked_inputs.save_manifest(output / source.name, manifest)
    if corpus(project) != before or watch.slept_seconds() >= 1:
        raise ValueError("Corpus changed or the host slept")
    data = {
        **result,
        "phase": phase,
        "workload": workload,
        "check_started_monotonic_s": started,
        "check_ended_monotonic_s": started + elapsed,
        "pre_exit_scratch_directories": [
            p.name for p in expected_tmp.iterdir() if p.is_dir()
        ],
        "check_wall_s": elapsed,
        "self_cpu_s": self_cpu,
        "self_max_rss_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
        "max_waited_child_rss_bytes": resource.getrusage(
            resource.RUSAGE_CHILDREN
        ).ru_maxrss
        * 1024,
        "input_map_identity": checked_inputs.identity(manifest),
        "input_map_files": len(manifest["files"]),
        "helper_sha256": helper_sha,
        "reader_source_sha256": hashlib.sha256(
            (project_checking.PROGRAMS / "ProjectRead.lean").read_bytes()
        ).hexdigest(),
        "reader_timings_ns": reader_timings,
        "artifact_leases": leases,
        "native": native,
        "spans": spans,
        "settings": {
            "lean_memory_mb": memory_limit_mb(),
            "lean_thread_arguments": lean_thread_arguments(),
        },
        "host": capacity(root),
    }
    write_json(report / "result.json", data)
    write_json(report / "reports-normalized.json", reports)


def validate_qualification(
    results: list[dict[str, Any]],
    reports: list[dict[str, Any]],
    batches: list[dict[str, Any]],
    settings: dict[str, Any],
    control: dict[str, Any],
) -> None:
    """Require equal complete checks, cleanup, source and real worker overlap."""
    validate_comparison(results, reports, workload=HEAVY_WORKLOAD)
    for result in results:
        if (
            result["settings"] != settings
            or result["reader_source_sha256"] != control["reader_source_sha256"]
            or result["helper_sha256"] != control["helper_sha256"]
        ):
            raise ValueError(
                "Qualification changed worker settings or installed reader"
            )
    if len(batches) != 2 or [batch["mode"] for batch in batches] != [
        "sequential",
        "concurrent",
    ]:
        raise ValueError("Both predeclared batch controls are required")
    for index, batch in enumerate(batches):
        if batch["status"] != "completed" or len(batch["commands"]) != 2:
            raise ValueError("A worker batch did not complete")
        for phase, receipt in zip(
            QUALIFICATION_PHASES[index * 2 : index * 2 + 2], batch["commands"]
        ):
            if receipt.get("command") != phase or receipt.get("post_reap_scratch") != {
                "root": f"tmp/{phase}",
                "remaining_directories": [],
                "error": None,
            }:
                raise ValueError("Post-reaping worker scratch evidence is incomplete")
        for evidence in (batch, *batch["commands"]):
            tree = evidence.get("process_tree")
            if (
                not tree
                or not tree["root_identity_bound"]
                or not tree["sample_count"]
                or tree["remaining_observed_descendants"]
                or tree.get("unresolved_observed_descendants", 1)
            ):
                raise ValueError("Process-tree observation or cleanup is incomplete")
        if any(
            not item["leader_reaped"] or item["cancelled_by_batch"]
            for item in batch["commands"]
        ):
            raise ValueError("A worker was cancelled or not reaped")
    first, second = batches[0]["commands"]
    if first["reaped_offset_s"] > second["launch_offset_s"]:
        raise ValueError("Sequential controls overlapped")
    commands = batches[1]["commands"]
    if max(item["launch_offset_s"] for item in commands) >= min(
        item["reaped_offset_s"] for item in commands
    ):
        raise ValueError("Concurrent worker processes did not overlap")
    parallel = results[2:]
    if max(item["check_started_monotonic_s"] for item in parallel) >= min(
        item["check_ended_monotonic_s"] for item in parallel
    ):
        raise ValueError("The two actual project checks did not overlap")
    if batches[1]["process_tree"]["sampled_max_lean_processes"] < 2:
        raise ValueError("Two live Lean processes were not observed together")


def qualify_two_workers(
    root: Path,
    python: Path,
    script: Path,
    environment: dict[str, str],
    binding: dict[str, Any],
    deadline: float,
) -> None:
    """Run two sequential and two simultaneous proof-heavier checks safely."""
    status = root / "report/worker-qualification.json"
    write_json(status, {"status": "running", "workload": HEAVY_WORKLOAD})
    batches = []
    settings = None
    repository = script.parents[2]
    try:
        settings = worker_settings(capacity(root))
        control = json.loads((root / "report/candidate-second/result.json").read_text())
        if (
            control["reader_source_sha256"]
            != binding["source_files"]["lean/ProjectRead.lean"]
        ):
            raise ValueError("The control is not the pinned installed reader")
        for phases, concurrent in (
            (QUALIFICATION_PHASES[:2], False),
            (QUALIFICATION_PHASES[2:], True),
        ):
            jobs = [
                (
                    phase,
                    worker_command(
                        python, script, root, phase, "check", HEAVY_WORKLOAD
                    ),
                    phase_environment(root, phase, environment, settings),
                )
                for phase in phases
            ]
            batches.append(
                run_batch(jobs, root, deadline, cwd=repository, concurrent=concurrent)
            )
        results = [
            json.loads((root / f"report/{phase}/result.json").read_text())
            for phase in QUALIFICATION_PHASES
        ]
        reports = [
            json.loads((root / f"report/{phase}/reports-normalized.json").read_text())
            for phase in QUALIFICATION_PHASES
        ]
        validate_qualification(
            results,
            reports,
            batches,
            settings,
            control,
        )
        for phase, result in zip(QUALIFICATION_PHASES, results):
            command(
                worker_command(python, script, root, phase, "verify", HEAVY_WORKLOAD),
                root,
                root / f"logs/{phase}-verify.log",
                deadline,
                cwd=repository,
                environment=phase_environment(root, phase, environment, settings),
                scratch_root=root / "tmp" / phase,
            )
            comparisons = json.loads(
                (root / f"report/{phase}/verification.json").read_text()
            )
            if len(comparisons) != 3:
                raise ValueError(
                    "Three actual-byte comparisons per worker are required"
                )
            for comparison in comparisons:
                validate_verification(comparison)
                if comparison["files"] != result["input_map_files"]:
                    raise ValueError(
                        "Actual-byte comparison covered only part of a worker map"
                    )
        write_json(
            status,
            {
                "status": "qualified",
                "workload": HEAVY_WORKLOAD,
                "source_sha256": WORKLOADS[HEAVY_WORKLOAD][0],
                "theorems_per_check": 12,
                "commit": binding["commit"],
                "settings": settings,
                "batches": batches,
                "launch_to_reaped_makespan_ratio": batches[0]["wall_s"]
                / batches[1]["wall_s"],
                "all_complete_reports_match": True,
                "all_actual_inputs_match": True,
                "lake_provenance": "unverified",
                "cleanup_complete": True,
                "cleanup_scope": (
                    "owned command groups reaped; observed PID/birth descendants "
                    "resolved/exited; per-worker scratch directories absent"
                ),
                "limitations": (
                    "one host/prepared project with shared caches; "
                    "repeated ring control; "
                    "Lean M/j are not OS quotas"
                ),
            },
        )
    except BaseException as error:
        write_json(
            status,
            {
                "status": "failed",
                "workload": HEAVY_WORKLOAD,
                "settings": settings,
                "batches": batches,
                "error": f"{type(error).__name__}: {str(error)[-6000:]}",
            },
        )
        raise


def orchestrate(
    root: Path,
    baseline: str,
    candidate: str,
    *,
    allow_reader_change: bool = False,
    qualify_workers: bool = False,
) -> None:
    """Prepare two pinned runtimes and run cold plus four fixed warm checks."""
    baseline, candidate = revision(baseline), revision(candidate)
    if sys.platform != "linux":
        raise ValueError("The hosted benchmark requires Linux")
    private_directory(root)
    if any(root.iterdir()):
        raise ValueError("Use an empty benchmark root")
    for name in (
        "logs",
        "revisions",
        "wheels",
        "runtimes",
        "results",
        "report",
        "cache",
        "tmp",
    ):
        private_directory(root / name)
    host = capacity(root)
    if host["free_bytes"] < 35 * GIB or host["memory_bytes"] < 12 * GIB:
        raise RuntimeError(
            "Benchmark preparation requires 35 GiB free disk and 12 GiB RAM"
        )
    write_json(root / "report/host.json", host)
    if qualify_workers:
        try:
            worker_settings(host)
        except RuntimeError as error:
            write_json(
                root / "report/worker-qualification.json",
                {
                    "status": "failed",
                    "stage": "capacity_preflight",
                    "workload": HEAVY_WORKLOAD,
                    "host": host,
                    "batches": [],
                    "error": str(error),
                },
            )
            raise
    deadline = time.monotonic() + 90 * 60
    repository = Path(__file__).resolve().parents[2]
    runtimes = {}
    bindings = {}
    for role, commit in (("baseline", baseline), ("candidate", candidate)):
        worktree = root / "revisions" / role
        command(
            ["git", "worktree", "add", "--detach", str(worktree), commit],
            root,
            root / f"logs/{role}-checkout.log",
            deadline,
            cwd=repository,
        )
        wheel_dir = root / "wheels" / role
        private_directory(wheel_dir)
        command(
            ["uv", "build", "backend", "--wheel", "--out-dir", str(wheel_dir)],
            root,
            root / f"logs/{role}-build.log",
            deadline,
            cwd=worktree,
        )
        runtime = root / "runtimes" / role
        command(
            ["uv", "venv", "--python", "3.12.16", str(runtime)],
            root,
            root / f"logs/{role}-venv.log",
            deadline,
            cwd=repository,
        )
        wheels = list(wheel_dir.glob("*.whl"))
        if len(wheels) != 1:
            raise ValueError("Expected one immutable runtime wheel")
        python = runtime / "bin/python"
        command(
            ["uv", "pip", "install", "--python", str(python), str(wheels[0])],
            root,
            root / f"logs/{role}-install.log",
            deadline,
            cwd=repository,
        )
        runtimes[role] = python
        inventory_code = (
            "import hashlib,json,sys,glitnir;from pathlib import Path;"
            "root=Path(glitnir.__file__).parent;"
            "assert root.resolve().is_relative_to(Path(sys.prefix).resolve());"
            "print(json.dumps({str(p.relative_to(root)):"
            "hashlib.sha256(p.read_bytes()).hexdigest() "
            "for p in root.rglob('*') if p.suffix in ('.py','.lean')}))"
        )
        installed = json.loads(
            subprocess.check_output(
                [str(python), "-c", inventory_code], text=True, timeout=30
            )
        )
        expected = {}
        for name in subprocess.check_output(
            [
                "git",
                "ls-tree",
                "-r",
                "--name-only",
                commit,
                "--",
                "backend/src/glitnir",
            ],
            cwd=repository,
            text=True,
            timeout=30,
        ).splitlines():
            if Path(name).suffix in (".py", ".lean"):
                relative = str(Path(name).relative_to("backend/src/glitnir"))
                expected[relative] = hashlib.sha256(
                    subprocess.check_output(
                        ["git", "show", f"{commit}:{name}"],
                        cwd=repository,
                        timeout=30,
                    )
                ).hexdigest()
        if installed != expected:
            raise ValueError("Installed runtime differs from its pinned source")
        bindings[role] = {
            "commit": commit,
            "source_files": installed,
            "wheel_sha256": hashlib.sha256(wheels[0].read_bytes()).hexdigest(),
        }
    write_json(root / "report/source-binding.json", bindings)
    versions = [
        subprocess.check_output(
            [
                str(p),
                "-c",
                "from glitnir.lean.project_inspection import TOOLCHAIN; "
                "from glitnir.lean.sandbox import sandbox_available; "
                "assert sandbox_available(); print(TOOLCHAIN)",
            ],
            text=True,
            timeout=30,
        ).strip()
        for p in runtimes.values()
    ]
    if len(set(versions)) != 1:
        raise ValueError("Toolchain versions differ")
    command(
        ["elan", "toolchain", "install", versions[0]],
        root,
        root / "logs/toolchain.log",
        deadline,
        cwd=repository,
    )
    fixture = repository / "backend/benchmarks/mathlib"
    project = root / "project"
    shutil.copytree(fixture, project)
    (project / "lean-toolchain").write_text(versions[0] + "\n")
    command(
        ["lake", "exe", "cache", "get"],
        root,
        root / "logs/cache-get.log",
        deadline,
        cwd=project,
    )
    command(
        ["lake", "build", *WORKLOADS],
        root,
        root / "logs/prepare.log",
        deadline,
        cwd=project,
    )
    for name in (
        *(name + ".lean" for name in WORKLOADS),
        "lakefile.toml",
        "lake-manifest.json",
    ):
        if (project / name).read_bytes() != (fixture / name).read_bytes():
            raise ValueError(f"Preparation changed the committed fixture: {name}")
    environment = dict(os.environ)
    environment.pop("GLITNIR_SERVER_TOKEN", None)
    environment.pop("GLITNIR_EXECUTION_BACKEND", None)
    environment["XDG_CACHE_HOME"] = str(root / "cache")
    for name in ("TMPDIR", "TMP", "TEMP"):
        environment[name] = str(root / "tmp")
    environment["GIT_TERMINAL_PROMPT"] = "0"
    script = Path(__file__).resolve()
    runs = [("cold-baseline", runtimes["baseline"])] + [
        (phase, runtimes["candidate" if phase.startswith("candidate") else "baseline"])
        for phase in PHASES
    ]
    for phase, python in runs:
        print(f"Starting {phase}", flush=True)
        command(
            worker_command(python, script, root, phase, "check"),
            root,
            root / f"logs/{phase}.log",
            deadline,
            cwd=repository,
            environment=phase_environment(root, phase, environment),
            scratch_root=root / "tmp" / phase,
        )
        if phase == "cold-baseline":
            cold = json.loads((root / f"report/{phase}/result.json").read_text())
            if cold.get("replay") != "full":
                raise ValueError("The cold phase did not perform a full replay")
    results = [
        json.loads((root / f"report/{p}/result.json").read_text()) for p in PHASES
    ]
    reports = [
        json.loads((root / f"report/{p}/reports-normalized.json").read_text())
        for p in PHASES
    ]
    for phase, result in zip(PHASES, results):
        role = "candidate" if phase.startswith("candidate") else "baseline"
        if (
            result["reader_source_sha256"]
            != bindings[role]["source_files"]["lean/ProjectRead.lean"]
        ):
            raise ValueError(
                "Reader source changed after installed-source verification"
            )
    validate_comparison(results, reports, allow_reader_change=allow_reader_change)
    for phase, python in runs:
        command(
            worker_command(python, script, root, phase, "verify"),
            root,
            root / f"logs/{phase}-verify.log",
            deadline,
            cwd=repository,
            environment=phase_environment(root, phase, environment),
            scratch_root=root / "tmp" / phase,
        )
    write_json(
        root / "report/summary.json",
        {
            "baseline": baseline,
            "candidate": candidate,
            "worker_qualification_requested": qualify_workers,
            "allowed_helper_changes": (
                ["ProjectRead.lean"] if allow_reader_change else []
            ),
            "all_report_fields_match": True,
            "input_map_identity": results[0]["input_map_identity"],
            "runs": [
                {
                    k: r[k]
                    for k in (
                        "phase",
                        "check_wall_s",
                        "self_cpu_s",
                        "stage_ms",
                        "spans",
                        "reader_timings_ns",
                    )
                }
                for r in results
            ],
            "cold": json.loads((root / "report/cold-baseline/result.json").read_text()),
            "qualification": (
                "Four predeclared warm runs; cold replay reported separately. "
                "All timings retained."
            ),
        },
    )

    if qualify_workers:
        qualify_two_workers(
            root,
            runtimes["candidate"],
            script,
            environment,
            bindings["candidate"],
            deadline,
        )


def main() -> None:
    """Parse the opt-in parent or installed-runtime worker command."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--baseline")
    parser.add_argument("--candidate")
    parser.add_argument("--allow-reader-change", action="store_true")
    parser.add_argument("--qualify-workers", action="store_true")
    parser.add_argument("--worker", choices=("check", "verify"))
    parser.add_argument(
        "--phase", choices=("cold-baseline", *PHASES, *QUALIFICATION_PHASES)
    )
    parser.add_argument(
        "--workload", choices=tuple(WORKLOADS), default=DEFAULT_WORKLOAD
    )
    arguments = parser.parse_args()
    root = arguments.root.absolute()
    if arguments.worker:
        if not arguments.phase:
            parser.error("--worker requires --phase")
        if (
            arguments.qualify_workers
            or arguments.allow_reader_change
            or arguments.baseline
            or arguments.candidate
        ):
            parser.error("Worker mode cannot take driver comparison options")
        worker(root, arguments.phase, arguments.worker == "verify", arguments.workload)
    else:
        if arguments.phase or arguments.workload != DEFAULT_WORKLOAD:
            parser.error("--phase/--workload are worker-only options")
        if not arguments.baseline or not arguments.candidate:
            parser.error("--baseline and --candidate are required")

        def interrupted(_signal: int, _frame: Any) -> None:
            raise KeyboardInterrupt("Benchmark orchestration interrupted")

        signal.signal(signal.SIGTERM, interrupted)
        orchestrate(
            root,
            arguments.baseline,
            arguments.candidate,
            allow_reader_change=arguments.allow_reader_change,
            qualify_workers=arguments.qualify_workers,
        )


if __name__ == "__main__":
    main()
