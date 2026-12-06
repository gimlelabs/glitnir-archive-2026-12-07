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
import threading
import time
from functools import wraps
from pathlib import Path
from typing import Any, Callable

GIB = 1024**3
MIN_FREE = 10 * GIB
MAX_LOG_BYTES = 16 * 1024**2
SOURCE_SHA = "9dcb85c6b95a7e4e85ead676ac93edca402bf07ae5225c7ff70e2e5c33fd0b82"
PHASES = ("baseline-before", "candidate-first", "baseline-after", "candidate-second")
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


def validate_comparison(
    results: list[dict[str, Any]],
    reports: list[dict[str, Any]],
    *,
    allow_reader_change: bool = False,
) -> None:
    """Reject timing comparisons unless all four checks did equivalent work."""
    if len(results) != 4 or len(reports) != 4:
        raise ValueError("Four predeclared warm checks are required")
    for result in results:
        theorems = result.get("theorems", [])
        if set(result.get("helper_sha256", {})) != set(HELPERS):
            raise ValueError("Missing complete helper byte identities")
        if (
            result.get("status") != "checked_snapshot"
            or result.get("replay") != "imports cached"
            or len(theorems) != 7
            or any(t.get("status") != "checked" for t in theorems)
        ):
            raise ValueError(
                "A warm run did not independently check all seven theorems"
            )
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


def command(
    arguments: list[str],
    root: Path,
    log: Path,
    deadline: float,
    *,
    cwd: Path,
    environment: dict[str, str] | None = None,
) -> None:
    """Bound preparation/check commands by elapsed time and remaining disk."""
    started = time.monotonic()
    initial = capacity(root)
    minimum_free = initial["free_bytes"]
    minimum_available = initial.get("available_memory_bytes")
    written = 0
    print(f"::notice title=Mathlib benchmark::{log.stem}", flush=True)
    with log.open("wb") as output:
        process = subprocess.Popen(
            arguments,
            cwd=cwd,
            env=environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            assert process.stdout is not None
            os.set_blocking(process.stdout.fileno(), False)
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                while True:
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
        finally:
            stop_group(process)
            if process.stdout is not None:
                process.stdout.close()
            receipt = {
                "returncode": process.returncode,
                "wall_s": time.monotonic() - started,
                "min_free_bytes": minimum_free,
                "leader_reaped": process.poll() is not None,
                "log_bytes": written,
                "min_available_memory_bytes": minimum_available,
                "capacity_sample_scope": (
                    "successful samples; breach values are in the raised error"
                ),
            }
            write_json(log.with_suffix(".json"), receipt)
            if (root / "report").is_dir():
                write_json(root / "report" / (log.stem + "-command.json"), receipt)


def corpus(project: Path) -> dict[str, Any]:
    """Bind every phase to the saved notebook, manifests and package revisions."""
    source = project / "MathlibProofs.lean"
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError("The prepared benchmark notebook changed")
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
                source.name,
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


def worker(root: Path, phase: str, verify: bool) -> None:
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
    if Path(os.environ.get("TMPDIR", "")) != root / "tmp":
        raise ValueError("Benchmark requires its private temporary root")
    private_directory(output)
    private_directory(report)
    source = project / "MathlibProofs.lean"
    before = corpus(project)
    if verify:
        manifest = checked_inputs.load_manifest(output / source.name)
        if manifest is None:
            raise ValueError("Missing captured input map")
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
            native.append(
                {
                    "program": program.name if program else "compile",
                    "wall_s": time.monotonic() - started,
                    "waited_child_cpu_s": usage.ru_utime
                    + usage.ru_stime
                    - cpu.ru_utime
                    - cpu.ru_stime,
                    "waited_child_major_faults": usage.ru_majflt - cpu.ru_majflt,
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
            expected_sha256=SOURCE_SHA,
            observed_inputs=captured,
            cancel=cancel,
            progress=lambda message: print(message, flush=True),
        )
    )
    elapsed = time.monotonic() - started
    self_cpu = time.process_time() - cpu
    if (
        result.get("status") != "checked_snapshot"
        or len(result.get("theorems", [])) != 7
        or any(t["status"] != "checked" for t in result["theorems"])
    ):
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
        raise ValueError("The benchmark did not independently check all seven theorems")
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


def orchestrate(
    root: Path, baseline: str, candidate: str, *, allow_reader_change: bool = False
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
        ["lake", "build", "MathlibProofs"],
        root,
        root / "logs/prepare.log",
        deadline,
        cwd=project,
    )
    for name in ("MathlibProofs.lean", "lakefile.toml", "lake-manifest.json"):
        if (project / name).read_bytes() != (fixture / name).read_bytes():
            raise ValueError(f"Preparation changed the committed fixture: {name}")
    environment = dict(os.environ)
    environment.pop("GLITNIR_SERVER_TOKEN", None)
    environment.pop("GLITNIR_EXECUTION_BACKEND", None)
    environment["XDG_CACHE_HOME"] = str(root / "cache")
    for name in ("TMPDIR", "TMP", "TEMP"):
        environment[name] = str(root / "tmp")
    environment["GIT_TERMINAL_PROMPT"] = "0"
    script = str(Path(__file__).resolve())
    runs = [("cold-baseline", runtimes["baseline"])] + [
        (phase, runtimes["candidate" if phase.startswith("candidate") else "baseline"])
        for phase in PHASES
    ]
    for phase, python in runs:
        print(f"Starting {phase}", flush=True)
        command(
            [
                str(python),
                script,
                "--root",
                str(root),
                "--worker",
                "check",
                "--phase",
                phase,
            ],
            root,
            root / f"logs/{phase}.log",
            deadline,
            cwd=repository,
            environment=environment,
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
            [
                str(python),
                script,
                "--root",
                str(root),
                "--worker",
                "verify",
                "--phase",
                phase,
            ],
            root,
            root / f"logs/{phase}-verify.log",
            deadline,
            cwd=repository,
            environment=environment,
        )
    write_json(
        root / "report/summary.json",
        {
            "baseline": baseline,
            "candidate": candidate,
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


def main() -> None:
    """Parse the opt-in parent or installed-runtime worker command."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--baseline")
    parser.add_argument("--candidate")
    parser.add_argument("--allow-reader-change", action="store_true")
    parser.add_argument("--worker", choices=("check", "verify"))
    parser.add_argument("--phase", choices=("cold-baseline", *PHASES))
    arguments = parser.parse_args()
    root = arguments.root.absolute()
    if arguments.worker:
        if not arguments.phase:
            parser.error("--worker requires --phase")
        worker(root, arguments.phase, arguments.worker == "verify")
    else:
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
        )


if __name__ == "__main__":
    main()
