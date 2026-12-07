"""Shared fixtures for the project-mode Lean checking tests."""

import contextlib
import hashlib
import importlib
import os
import selectors
import shutil
import stat
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Iterator
from pathlib import Path
from types import ModuleType, SimpleNamespace
from typing import NoReturn

import pytest

from glitnir.lean.checked_inputs import InputManifest
from glitnir.lean.project_snapshot import ProjectSnapshot
from glitnir.preview import snapshot as preview_snapshot
from glitnir.providers import EvidenceProvider, EvidenceRequest, Providers
from glitnir.service import preview as source_preview
from glitnir.service import runs as source_runs
from glitnir.service.preview import SourcePreviewService


@pytest.fixture
def report_staging(tmp_path, request):
    """A frozen artifact tree with realistic CAS leaf links and separate builds."""
    module = getattr(request, "param", "Own")
    artifacts = tmp_path / "snapshot/artifacts"
    artifacts.mkdir(parents=True)
    store = tmp_path / "store"
    store.mkdir()
    names = [
        "Library/One.olean",
        "Library/Deep/Two.olean",
        "Library/Deep/Two.olean.private",
        "Foo/Other.olean",
        "Foo/Bar/Child.olean",
        "Foo/Bar/Child.olean.server",
    ]
    digests = {}
    for name in names:
        digest = hashlib.sha256(name.encode()).hexdigest()
        stored = store / digest[:2] / digest
        stored.parent.mkdir(exist_ok=True)
        stored.write_bytes(name.encode())
        stored.chmod(0o400)
        target = artifacts / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(stored)
        digests["artifacts/" + name] = digest
    root = tmp_path / "check"
    root.mkdir()
    builds = {}
    for key in ("reference", "candidate"):
        builds[key] = root / key
        own = builds[key] / Path(*module.split("."))
        own.parent.mkdir(parents=True)
        for suffix in (".olean", ".olean.server", ".olean.private"):
            Path(str(own) + suffix).write_bytes(key.encode() + suffix.encode())
    frozen = SimpleNamespace(
        root=root,
        builds=builds,
        cancel=threading.Event(),
        deadline=time.monotonic() + 60,
        snapshot=ProjectSnapshot(
            root=artifacts.parent,
            toolchain=tmp_path / "toolchain",
            artifacts=artifacts,
            source=tmp_path / "Source.lean",
            setup={},
            identity="",
            bytes=0,
            files=len(digests),
            digests=digests,
            stores={"artifacts": store},
        ),
    )
    return frozen, SimpleNamespace(module=module)


@pytest.fixture
def mathlib_benchmark_script(monkeypatch: pytest.MonkeyPatch) -> ModuleType:
    """Load the optional benchmark driver without running its CLI."""
    import importlib.util

    script = Path(__file__).parent.parent / "scripts/benchmark_mathlib.py"
    monkeypatch.syspath_prepend(str(script.parent))
    spec = importlib.util.spec_from_file_location(
        "mathlib_benchmark_under_test", script
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture
def benchmark_resources_script(monkeypatch: pytest.MonkeyPatch) -> ModuleType:
    """Import the diagnostic process sampler without starting a command."""
    import importlib

    monkeypatch.syspath_prepend(str(Path(__file__).parent.parent / "scripts"))
    return importlib.import_module("benchmark_resources")


@pytest.fixture
def proc_table(tmp_path):
    """Write synthetic kernel stat rows, replacing the whole observed table."""
    root = tmp_path / "proc"
    root.mkdir()

    def write(rows):
        for directory in root.iterdir():
            shutil.rmtree(directory)
        for row in rows:
            fields = ["0"] * 22
            fields[0] = row.get("state", "S")
            fields[1] = str(row["parent"])
            fields[11] = str(row.get("user", 0))
            fields[12] = str(row.get("system", 0))
            fields[13] = fields[14] = "10000000"  # child CPU must not count twice
            fields[19] = str(row["start"])
            fields[21] = str(row.get("pages", 0))
            directory = root / str(row["pid"])
            directory.mkdir()
            (directory / "stat").write_text(
                f'{row["pid"]} ({row.get("name", "lean")}) ' + " ".join(fields) + "\n"
            )

    return root, write


@pytest.fixture
def benchmark_batch_root(tmp_path):
    """Private log/report roots for real supervised command-batch regressions."""
    for name in ("logs", "report"):
        (tmp_path / name).mkdir(mode=0o700)
    return tmp_path


@pytest.fixture
def qualification_evidence():
    """Independent complete receipts for semantic, budget and cleanup gates."""
    settings = {"lean_memory_mb": 14336, "lean_thread_arguments": ["-j2"]}
    helpers = {
        name: "b" * 64
        for name in (
            "ProjectRead.lean",
            "ProjectReport.lean",
            "ProjectReplay.lean",
        )
    }

    def tree():
        return {
            "root_identity_bound": True,
            "sample_count": 10,
            "remaining_observed_descendants": 0,
            "unresolved_observed_descendants": 0,
            "sampled_max_lean_processes": 2,
        }

    results = []
    for started, ended in ((1, 5), (6, 10), (11, 16), (11.2, 16.2)):
        results.append(
            {
                "status": "checked_snapshot",
                "replay": "imports cached",
                "source_sha256": (
                    "b65bc83085d1c40691c3ee44f9e011039b"
                    "33884952e2abe8626907428477b1c7"
                ),
                "theorems": [
                    {"name": f"polynomial_{index:02}", "status": "checked"}
                    for index in range(12)
                ],
                "input_map_identity": "a" * 64,
                "snapshot_bytes": 123,
                "helper_sha256": dict(helpers),
                "reader_source_sha256": "b" * 64,
                "settings": dict(settings),
                "pre_exit_scratch_directories": ["glitnir-seccomp-live"],
                "check_started_monotonic_s": started,
                "check_ended_monotonic_s": ended,
                "artifact_leases": [
                    {"used_count": 123, "used_sha256": "d" * 64, "added_bytes": 0}
                ],
            }
        )
    batches = []
    for mode, intervals in (
        ("sequential", ((0, 4), (5, 9))),
        ("concurrent", ((0, 5), (0.2, 5.2))),
    ):
        batches.append(
            {
                "mode": mode,
                "status": "completed",
                "process_tree": tree(),
                "commands": [
                    {
                        "command": f"heavy-{mode}-{index + 1}",
                        "post_reap_scratch": {
                            "root": f"tmp/heavy-{mode}-{index + 1}",
                            "remaining_directories": [],
                            "error": None,
                        },
                        "launch_offset_s": begin,
                        "reaped_offset_s": end,
                        "leader_reaped": True,
                        "cancelled_by_batch": False,
                        "process_tree": tree(),
                    }
                    for index, (begin, end) in enumerate(intervals)
                ],
            }
        )
    reports = [
        {"reference": {"constants": []}, "candidate": {"constants": []}}
        for _ in results
    ]
    control = {"reader_source_sha256": "b" * 64, "helper_sha256": helpers}
    return results, reports, batches, settings, control


@pytest.fixture
def held_records_transaction():
    """Hold a records transaction in a real child process until released."""
    script = """import hashlib,sys
from pathlib import Path
from glitnir.notebook.records_lock import records_transaction
from glitnir.notebook.check_records import load_records,records_from_check,save_records
path=Path(sys.argv[1])
with records_transaction(path):
    print('ready',flush=True)
    sys.stdin.readline()
    if sys.argv[2]=='write':
        text=path.read_text()
        result={'source_sha256':hashlib.sha256(text.encode()).hexdigest(),
                'environment_sha256':'','withheld':None,'theorems':[]}
        records=load_records(path) or records_from_check(text,result,'f'*64)
        records['writer_notes']={**records.get('writer_notes',{}),'child':True}
        save_records(path,records)
"""

    @contextlib.contextmanager
    def held(notebook, *, write=False):
        process = subprocess.Popen(
            [sys.executable, "-c", script, str(notebook), "write" if write else "hold"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                assert selector.select(10), "records-lock child did not start"
            assert process.stdout.readline().strip() == "ready", process.stderr.read()
            yield process
        finally:
            try:
                process.communicate("\n", timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.communicate(timeout=5)

    return held


@pytest.fixture
def large_checked_input_manifest() -> InputManifest:
    """A bounded full-Mathlib-sized map with realistic long source paths."""
    from glitnir.lean.checked_inputs import FORMAT

    files = [
        {
            "name": "toolchain/bin/lean",
            "root": "toolchain",
            "path": "bin/lean",
            "digest": "a" * 64,
        }
    ]
    for i in range(100_000):
        path = (
            ".lake/packages/library/Mathematics/Compatibility/"
            f"{'Qualified' * 10}/Example{i:06d}.lean"
        )
        files.append(
            {
                "name": f"sources/{path}",
                "root": "project",
                "path": path,
                "digest": "b" * 64,
            }
        )
    return {
        "format": FORMAT,
        "header": "c" * 64,
        "modules": ["Mathlib"],
        "files": files,
        "inventory": {"toolchain": "d" * 64, "project": "e" * 64},
        "unsupported": [
            "Lake build-input provenance is unverified; captured bytes are compared."
        ],
    }


#: The frozen compatibility corpus: record sets written by earlier builds.
COMPAT = Path(__file__).parent / "fixtures" / "compat"
#: Every frozen record set under `COMPAT / "records"`; a new set is added here
#: (see the fixtures README), and a test checks the list against the directory.
COMPAT_SETS = ("dev-build-0.1.9", "glitnir-0.2.3", "glitnir-0.2.3-provider")

#: The frozen sample provider's directory and its one wheel.
SAMPLE_PROVIDER = Path(__file__).parent / "fixtures" / "sample_provider"
SAMPLE_WHEEL = SAMPLE_PROVIDER / "glitnir_sample_provider-1.0.0-py3-none-any.whl"

#: `Example.Helper` as `prepared_lean_project` builds it.
EXAMPLE_HELPER = "def helper : Nat := 1\n"

#: The notebook `lake` writes.
LAKE_NOTEBOOK = "import Demo.View\n\ndef c := 1\n-- @view circuit c\ndef later := 2\n"

#: The modules that may bind the names a test patches on the preview service.
SERVICE_MODULES = (
    "glitnir.service.preview",
    "glitnir.service.runs",
    "glitnir.service.views",
)

#: Where the service holds a worker thread, or None when idle: an attribute of
#: the service or a dotted path through one of its components.
WORKER_ATTRIBUTES = (
    "_worker",
    "_inspection_worker",
    "_runs._evidence_worker",
    "_runs._decision_worker",
    "_views._view_worker",
    "proof_steps._worker",
)


def settle(service: source_preview.SourcePreviewService, timeout: float = 30.0) -> None:
    """Wait up to `timeout` seconds for each worker thread the service holds.

    Fails if any worker is still alive afterwards, so a stuck worker fails the
    test instead of hanging the suite.
    """
    stuck = []
    for attribute in WORKER_ATTRIBUTES:
        worker = service
        for name in attribute.split("."):
            worker = getattr(worker, name)
        if worker is not None:
            worker.join(timeout=timeout)
            if worker.is_alive():
                stuck.append(attribute)
    if stuck:
        raise AssertionError(f"workers still running after {timeout}s: {stuck}")


def sha(text: str) -> str:
    """The SHA-256 of `text` encoded as UTF-8, as the notebook hash is."""
    return hashlib.sha256(text.encode()).hexdigest()


def raises(error: BaseException) -> Callable[..., NoReturn]:
    """Return a stand-in callable that raises `error` whatever it is given."""

    def call(*_arguments, **_options) -> NoReturn:
        raise error

    return call


def evidence_provider(
    imports: tuple[str, ...] = (), unavailable: str | None = None
) -> EvidenceProvider:
    """A minimal `simulate` evidence provider, unavailable with the given reason."""
    return EvidenceProvider(
        name="demo",
        verbs=frozenset({"simulate"}),
        imports=imports,
        preamble="",
        marker="m:",
        parse=lambda verb, target, options: EvidenceRequest(verb, target, {}),
        command=lambda request: "",
        compute=lambda request, payload: {},
        unavailable=lambda: unavailable,
    )


def lake(tmp_path, monkeypatch, import_arts, asked=None, required_sha256=None):
    """A Lake notebook whose inspected setup provides `import_arts`.

    The modules each inspection was asked to add are appended to `asked`; when
    `required_sha256` is given, each inspection must be of that digest.
    Returns the notebook path and the toolchain directory.
    """
    from glitnir.lean import provider_lean

    (tmp_path / "lakefile.toml").write_text('name = "demo"\n')
    source = tmp_path / "Note.lean"
    source.write_text(LAKE_NOTEBOOK)
    toolchain = tmp_path / "toolchain"
    toolchain.mkdir()
    monkeypatch.setattr(provider_lean, "_toolchain", lambda: toolchain)

    def inspect(path, *, expected_sha256, cancel, imports=()):
        assert path == source
        assert required_sha256 in (None, expected_sha256)
        if asked is not None:
            asked.append(imports)
        return {
            "status": "resolved",
            "setup": {
                "name": "Note",
                "isModule": False,
                "importArts": import_arts,
                "plugins": [],
                "dynlibs": [],
                "options": {},
            },
            "resolution": {"inputs": []},
        }

    monkeypatch.setattr(provider_lean, "inspect_project", inspect)
    return source, toolchain


def patch_service_name(monkeypatch, name: str, value) -> None:
    """Replace `name` on every service module that binds it.

    The preview service's names are bound in several modules, and a test must
    patch each one that looks the name up. Fail if no listed module binds it, so
    a name that moved cannot leave a test patching nothing.
    """
    patched = False
    for module_name in SERVICE_MODULES:
        module = importlib.import_module(module_name)
        if hasattr(module, name):
            monkeypatch.setattr(module, name, value)
            patched = True
    if not patched:
        pytest.fail(f"no service module binds {name!r}")


def _live_gate_set() -> bool:
    """Whether this run requires the live Lean tests rather than skipping them."""
    return (
        os.environ.get("GLITNIR_REQUIRE_PROJECT_INSPECTION") == "1"
        and os.environ.get("GLITNIR_TEST_PROOF_TRACE") == "1"
    )


@pytest.hookimpl(tryfirst=True)
def pytest_collection_modifyitems(items):
    """Mark every `test_live_` test `live`; CI selects jobs with `-m`."""
    for item in items:
        if getattr(item, "originalname", item.name).startswith("test_live_"):
            item.add_marker(pytest.mark.live)


@pytest.hookimpl(wrapper=True)
def pytest_runtest_makereport(item, call):
    """Under the live gate a live test that skips fails instead.

    The live CI job runs only `live` tests, so a skip there would pass it with
    nothing checked.
    """
    report = yield
    live = item.get_closest_marker("live") is not None
    if report.skipped and live and _live_gate_set():
        reason = report.longrepr
        if isinstance(reason, tuple):  # (path, line, reason)
            reason = reason[-1]
        report.outcome = "failed"
        report.longrepr = f"A live test skipped under the live gate: {reason}"
    return report


#: The `user_properties` key a live test's project checks are recorded under.
CHECK_STAGES = "check_stages"


class _StageReporter:
    """Write each recorded check's stage times after its test's outcome.

    The private Forseti provider has the same reporter in its own test suite;
    the two test trees register it under different names.

    The live jobs capture test output, so a print would show only for a
    failure; this line is in every CI log and says where a check's time goes.
    """

    def __init__(self, config) -> None:
        self._config = config

    @pytest.hookimpl(trylast=True)
    def pytest_runtest_logreport(self, report):
        if report.when != "call":
            return
        from glitnir.lean.project_checking import stage_summary

        writer = self._config.pluginmanager.get_plugin("terminalreporter")
        if writer is None:
            return
        for key, value in report.user_properties:
            if key == CHECK_STAGES:
                label, stage_ms = value
                writer.write_line(f"check stages {label}: {stage_summary(stage_ms)}")


def pytest_configure(config):
    """Report the stage times live tests record (`record_check_stages`)."""
    config.pluginmanager.register(_StageReporter(config), "glitnir-check-stages")


@pytest.fixture(autouse=True)
def record_check_stages(request, monkeypatch):
    """Record the stage times of every project check a live test runs.

    `check_project` and `check_candidate` are wrapped, unchanged otherwise, so
    the live job's log shows each check's stages (`_StageReporter`).
    """
    if request.node.get_closest_marker("live") is None:
        return
    from glitnir.lean import project_checking

    def record(label, stage_ms):
        request.node.user_properties.append((CHECK_STAGES, (label, dict(stage_ms))))

    check_project = project_checking.check_project
    check_candidate = project_checking.check_candidate

    def project(source, **options):
        result = check_project(source, **options)
        if isinstance(result.get("stage_ms"), dict):
            record(f"{request.node.name} {Path(source).name}", result["stage_ms"])
        return result

    def candidate(source, **options):
        stage_ms = options.setdefault("stage_ms", {})
        try:
            return check_candidate(source, **options)
        finally:
            record(f"{request.node.name} {Path(source).name} candidate", stage_ms)

    monkeypatch.setattr(project_checking, "check_project", project)
    monkeypatch.setattr(project_checking, "check_candidate", candidate)


@pytest.fixture(autouse=True)
def no_startup_sweep(monkeypatch):
    """Keep startup sweeps out of the developer's real temp directory."""
    monkeypatch.setattr("glitnir.service.cli.sweep_stale_scratch", lambda: None)
    monkeypatch.setattr("glitnir.service.server.sweep_stale_scratch", lambda: None)


@pytest.fixture(autouse=True)
def no_caffeinate(monkeypatch):
    """Start no caffeinate, which tests patching `subprocess.Popen` would catch."""
    monkeypatch.setattr("glitnir.lean.awake._enabled", lambda: False)


@pytest.fixture
def sample_provider_wheel(monkeypatch: pytest.MonkeyPatch) -> Iterator[Path]:
    """Put the frozen sample provider's wheel on `sys.path`, as if installed.

    Python imports the package and reads its entry point from the wheel
    itself. Its module is forgotten afterwards, with the wheel off the path.
    """
    monkeypatch.syspath_prepend(str(SAMPLE_WHEEL))
    importlib.invalidate_caches()
    yield SAMPLE_WHEEL
    sys.modules.pop("glitnir_sample_provider", None)


@pytest.fixture
def durable_writes(monkeypatch: pytest.MonkeyPatch) -> list[str]:
    """Record, in order, each `os.replace` and what each `os.fsync` synced.

    An entry is "replace", or "file" or "directory" for the kind of the
    descriptor synced; both calls still do their work.
    """
    events: list[str] = []
    fsync, replace = os.fsync, os.replace

    def recording_fsync(descriptor: int) -> None:
        """Note whether a file or a directory is synced, then sync it."""
        mode = os.fstat(descriptor).st_mode
        events.append("directory" if stat.S_ISDIR(mode) else "file")
        fsync(descriptor)

    def recording_replace(*args: object, **kwargs: object) -> None:
        """Note the replace, then make it."""
        events.append("replace")
        replace(*args, **kwargs)  # type: ignore[arg-type]

    monkeypatch.setattr(os, "fsync", recording_fsync)
    monkeypatch.setattr(os, "replace", recording_replace)
    return events


@pytest.fixture
def no_installed_providers(monkeypatch: pytest.MonkeyPatch) -> None:
    """Discover no provider, whatever is installed beside the backend.

    A snapshot of the frozen corpus then depends only on its saved files, not
    on a provider that happens to be installed in the test environment.
    """
    monkeypatch.setattr("glitnir.providers._entry_points", lambda: [])


@pytest.fixture
def awake_depth(monkeypatch):
    """Replace a module's `awake` with one that counts the blocks holding it.

    `awake_depth(module)` returns a one-item list holding the current depth,
    so a fake stage can assert that the run keeps the computer awake.
    """

    def install(module):
        depth = [0]

        @contextlib.contextmanager
        def counted():
            depth[0] += 1
            try:
                yield
            finally:
                depth[0] -= 1

        monkeypatch.setattr(module, "awake", counted)
        return depth

    return install


@pytest.fixture
def draw_each_alone(monkeypatch):
    """Fake the preview's view runs with a fake of one view's drawing.

    `draw_each_alone(render)` replaces `views.render_project_views`
    with a run that draws each of its views with `render`, called with
    the notebook, then `line`, `kind`, `name`, `using` and the run's other
    options.
    """

    def install(render):
        def run(path, *, views, **options):
            return {
                "views": [
                    render(
                        path, line=line, kind=kind, name=name, using=using, **options
                    )
                    for line, kind, name, using in views
                ]
            }

        monkeypatch.setattr("glitnir.service.views.render_project_views", run)

    return install


@pytest.fixture(scope="session")
def session_replay_cache(tmp_path_factory):
    """One private replay cache directory shared by this session's live tests."""
    return tmp_path_factory.mktemp("replay-cache") / "glitnir" / "replay"


@pytest.fixture(autouse=True)
def private_replay_cache(request, tmp_path_factory, session_replay_cache, monkeypatch):
    """Keep records of replayed imports out of the developer's real cache.

    Live tests (anything using `project_toolchain`) share one session cache, so
    the minutes-long kernel replay of an import closure runs once and later
    tests reuse its record; the record is keyed by every imported file, so a
    test that changes its imports simply misses. Every other test gets its own
    empty cache, so stub-driven tests never see another test's entries. A live
    test that needs a cold cache requests `fresh_replay_cache`.
    """
    if "project_toolchain" in request.fixturenames:
        directory = session_replay_cache
    else:
        directory = tmp_path_factory.mktemp("replay-cache") / "glitnir" / "replay"
    monkeypatch.setattr("glitnir.lean.replay_cache.cache_directory", lambda: directory)


@pytest.fixture(scope="session")
def session_artifact_store(tmp_path_factory):
    """One private artifact store shared by this session's live tests."""
    return tmp_path_factory.mktemp("artifact-store") / "glitnir" / "artifacts"


@pytest.fixture(autouse=True)
def private_artifact_store(
    request, tmp_path_factory, session_artifact_store, monkeypatch
):
    """Keep stored snapshot inputs out of the developer's real cache.

    Live tests share one session store, as they share the replay cache, so a
    dependency closure is stored once; every other test gets its own.
    """
    if "project_toolchain" in request.fixturenames:
        directory = session_artifact_store
    else:
        directory = tmp_path_factory.mktemp("artifact-store") / "glitnir" / "artifacts"
    monkeypatch.setattr(
        "glitnir.lean.artifact_store.store_directory", lambda: directory
    )
    return directory


@pytest.fixture
def fresh_replay_cache(private_replay_cache, tmp_path_factory, monkeypatch):
    """Give one test its own empty replay cache, whatever ran before it.

    Required by tests that assert a cold (`full`, `imports-only`) first replay,
    or that record, prune or tamper with entries. Depending on
    `private_replay_cache` makes this patch apply after the default one.
    """
    directory = tmp_path_factory.mktemp("fresh-replay-cache") / "glitnir" / "replay"
    monkeypatch.setattr("glitnir.lean.replay_cache.cache_directory", lambda: directory)
    return directory


@pytest.fixture
def project_toolchain(request):
    """Run live Lean tests only when opted in; then require Lean and a sandbox.

    Each live test copies the project's dependencies (gigabytes with Mathlib)
    into a snapshot, so installing Lean alone must not start them. A test using
    it must be named `test_live_`: CI runs those, and only those, with Lean.
    """
    from glitnir.lean.project_inspection import _toolchain
    from glitnir.lean.sandbox import sandbox_available

    if not getattr(request.node, "originalname", "").startswith("test_live_"):
        pytest.fail("A test needing live Lean must be named test_live_...")
    if os.environ.get("GLITNIR_REQUIRE_PROJECT_INSPECTION") != "1":
        pytest.skip("live Lean test: set GLITNIR_REQUIRE_PROJECT_INSPECTION=1 to run")
    try:
        toolchain = _toolchain()
    except ValueError:
        from glitnir.lean.project_inspection import TOOLCHAIN

        pytest.fail(f"project inspection gate requires installed {TOOLCHAIN}")
    assert sandbox_available(), "live project inspection requires a sandbox"
    return toolchain


@pytest.fixture(scope="session")
def regular_toolchain_factory(tmp_path_factory):
    """Materialize vendor links only for full-match positive controls.

    The installed tree is never changed. Only capture-selected libraries and
    the real lean/lake binaries are copied; native checks still run those bytes.
    Separate unsafe-link tests retain the production Unverified behavior.
    """
    from glitnir.lean.project_inspection import _toolchain_directory

    copies = {}

    def materialize(original):
        links = [p for p in (original / "lib").rglob("*") if p.is_symlink()]
        if original in copies:
            return copies[original]
        assert all(p.resolve().is_relative_to(original) for p in links)
        root = (
            tmp_path_factory.mktemp("regular-toolchain")
            / "toolchains"
            / _toolchain_directory()
        )
        (root / "bin").mkdir(parents=True)
        for name in ("lean", "lake"):
            shutil.copy2(original / "bin" / name, root / "bin" / name)
        shutil.copytree(
            original / "lib",
            root / "lib",
            symlinks=False,
            ignore=lambda _directory, names: [
                name for name in names if Path(name).suffix in (".a", ".ilean", ".tbd")
            ],
        )
        copies[original] = root
        return root

    return materialize


@pytest.fixture
def regular_input_toolchain(project_toolchain, regular_toolchain_factory, monkeypatch):
    """Select a real no-link capture tree for native full-input-match controls."""
    regular = regular_toolchain_factory(project_toolchain)
    if regular != project_toolchain:
        monkeypatch.setenv("ELAN_HOME", str(regular.parent.parent))
    return regular


def build_example_project(root, toolchain, helper=EXAMPLE_HELPER):
    """Write and build the minimal `Example` project at `root`.

    `Example` imports `Example.Helper`, whose source is `helper`.
    """
    import subprocess

    from glitnir.lean.project_inspection import TOOLCHAIN

    (root / "src/Example").mkdir(parents=True)
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "example"\n[[lean_lib]]\nname = "Example"\nsrcDir = "src"\n'
        "[lean_lib.leanOptions]\nautoImplicit = false\n"
    )
    (root / "src/Example/Helper.lean").write_text(helper)
    (root / "src/Example.lean").write_text(
        "import Example.Helper\ntheorem result : helper = 1 := rfl\n"
    )
    subprocess.run(
        [str(toolchain / "bin/lake"), "--keep-toolchain", "build", "Example"],
        cwd=root,
        check=True,
        capture_output=True,
        timeout=180,
        env={**os.environ, "LEAN_SYSROOT": str(toolchain)},
    )
    return root


#: The corpus project's files a frozen record set holds, besides its sidecars
#: and its `lean-toolchain`.
COMPAT_PROJECT_FILES = (
    "lakefile.toml",
    "Compat.lean",
    "Other.lean",
    "assets/figure.png",
)


def build_compat_project(root: Path, toolchain: Path, record: Path) -> Path:
    """Copy the corpus project of the frozen set `record` to `root` and build it.

    The sidecars are left behind, and `lean-toolchain` declares the one Lean
    version this build supports (`TOOLCHAIN`), not the frozen set's. Returns
    the notebook.
    """
    import subprocess

    from glitnir.lean.project_inspection import TOOLCHAIN

    for name in COMPAT_PROJECT_FILES:
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(record / name, root / name)
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    result = subprocess.run(
        [str(toolchain / "bin/lake"), "--keep-toolchain", "build"],
        cwd=root,
        capture_output=True,
        text=True,
        timeout=300,
        env={**os.environ, "LEAN_SYSROOT": str(toolchain)},
    )
    assert result.returncode == 0, result.stdout + result.stderr
    return root / "Compat.lean"


@pytest.fixture
def prepared_lean_project(tmp_path, project_toolchain):
    """Build a test-owned minimal project with the installed adapter toolchain."""
    return build_example_project(tmp_path / "project", project_toolchain)


@pytest.fixture
def freshness_project(tmp_path: Path, project_toolchain: Path) -> Path:
    """Build a checked claim over two imports and one embedded text input."""
    import subprocess

    from glitnir.lean.project_inspection import TOOLCHAIN

    root = tmp_path / "freshness"
    modules = root / "src/Example"
    modules.mkdir(parents=True)
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "freshness"\n[[lean_lib]]\nname = "Example"\nsrcDir = "src"\n'
    )
    (modules / "payload.txt").write_text("before")
    (modules / "Leaf.lean").write_text(
        'def payload : String := include_str "payload.txt"\n'
    )
    (modules / "Helper.lean").write_text(
        "import Example.Leaf\ndef wrapped : String := payload\n"
    )
    (root / "src/Example.lean").write_text(
        'import Example.Helper\ntheorem result : wrapped = "before" := rfl\n'
    )
    subprocess.run(
        [str(project_toolchain / "bin/lake"), "--keep-toolchain", "build", "Example"],
        cwd=root,
        check=True,
        capture_output=True,
        timeout=180,
        env={**os.environ, "LEAN_SYSROOT": str(project_toolchain)},
    )
    return root


@pytest.fixture(scope="session")
def replay_records(tmp_path_factory):
    """Record each base closure's full replay once per session, on first use.

    Returns `record(helper, toolchain)`: the directory of a replay cache holding
    one record, of the closure `Example` imports when `Example.Helper` is
    `helper`, made by a cold full check of a project of its own. Tests never use
    it directly; `recorded_replay_cache` gives each one a private copy.
    """
    import hashlib
    import json

    from glitnir.lean import replay_cache
    from glitnir.lean.project_checking import check_project

    recorded = {}

    def record(helper, toolchain):
        if helper not in recorded:
            root = build_example_project(
                tmp_path_factory.mktemp("recorded-project") / "project",
                toolchain,
                helper,
            )
            directory = (
                tmp_path_factory.mktemp("recorded-replay") / "glitnir" / "replay"
            )
            # Build messages (a linter warning, say) are kept in the `.olean`
            # with the source's absolute path, so no other project's build of
            # the same source would match this record.
            olean = root / ".lake/build/lib/lean/Example/Helper.olean"
            assert (
                str(root).encode() not in olean.read_bytes()
            ), "Example.Helper must build without messages to be recorded once"
            source = root / "src/Example.lean"
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            with pytest.MonkeyPatch.context() as patch:
                patch.setattr(replay_cache, "cache_directory", lambda: directory)
                result = check_project(source, expected_sha256=digest)
            assert result["status"] == "checked_snapshot", result
            assert result["replay"] == "full", result
            (entry,) = directory.glob("*.json")
            assert json.loads(entry.read_text())["extendable"] is True
            recorded[helper] = directory
        return recorded[helper]

    return record


@pytest.fixture
def recorded_replay_cache(fresh_replay_cache, project_toolchain, replay_records):
    """Start one test's replay cache from a recorded base closure.

    Returns `seed(helper=EXAMPLE_HELPER)`, which copies the session's record of
    that base (see `replay_records`) into this test's own cache and returns it.
    The test then checks over a recorded, `extendable` base without paying its
    full replay, and whatever it records or tampers with stays its own. Tests
    asserting the cold path itself use `fresh_replay_cache` instead.
    """
    import shutil

    def seed(helper=EXAMPLE_HELPER):
        fresh_replay_cache.parent.mkdir(mode=0o700)
        shutil.copytree(replay_records(helper, project_toolchain), fresh_replay_cache)
        return fresh_replay_cache

    return seed


@pytest.fixture
def private_import_project(tmp_path, project_toolchain):
    """Build a public module whose dependency has a non-exported private import."""
    import subprocess

    from glitnir.lean.project_inspection import TOOLCHAIN

    root = tmp_path / "private-import-project"
    (root / "src/Boundary").mkdir(parents=True)
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "boundary"\n[[lean_lib]]\nname = "Boundary"\nsrcDir = "src"\n'
    )
    (root / "src/Boundary/Hidden.lean").write_text(
        "module\n@[expose] public section\n" "axiom hiddenAxiom : False\n"
    )
    (root / "src/Boundary/Dependency.lean").write_text(
        "module\nimport Boundary.Hidden\n@[expose] public section\n"
        "theorem dependencyTrue : True := True.intro\n"
        "theorem dependsOnHidden : False := hiddenAxiom\n"
    )
    (root / "src/Boundary.lean").write_text(
        "module\npublic import Boundary.Dependency\n@[expose] public section\n"
        "theorem result : True := dependencyTrue\n"
    )
    subprocess.run(
        [str(project_toolchain / "bin/lake"), "--keep-toolchain", "build", "Boundary"],
        cwd=root,
        check=True,
        capture_output=True,
        timeout=180,
        env={**os.environ, "LEAN_SYSROOT": str(project_toolchain)},
    )
    return root


@pytest.fixture
def project_snapshot_inputs(tmp_path):
    """Small inert files for input-capture tests; they are never executed."""
    root = tmp_path / "project"
    toolchain = tmp_path / "toolchain"
    root.mkdir()
    (toolchain / "bin").mkdir(parents=True)
    (toolchain / "lib/lean").mkdir(parents=True)
    (toolchain / "bin/lean").write_bytes(b"inert toolchain")
    (toolchain / "lib/lean/Lean.olean").write_bytes(b"trusted library")
    source = root / "A.lean"
    source.write_text("theorem t : True := True.intro\n")
    artifact = root / "Dependency.olean"
    artifact.write_bytes(b"dependency version one")
    setup = {
        "name": "A",
        "isModule": False,
        "importArts": {"Dependency": [[str(artifact)]]},
        "plugins": [],
        "dynlibs": [],
        "options": {},
    }
    return root, toolchain, source, artifact, setup


@pytest.fixture
def snapshot_paths(tmp_path):
    """One short-lived pinned-directory reader and regular sibling inputs."""
    import threading
    import time

    from glitnir.lean.project_snapshot import _CapturePaths

    parent = tmp_path.resolve() / "inputs"
    parent.mkdir()
    for name in ("first", "second"):
        (parent / name).write_bytes(name.encode())
    cancel = threading.Event()
    paths = _CapturePaths(time.monotonic() + 60, cancel)
    try:
        yield paths, parent, cancel
    finally:
        paths.close()


@pytest.fixture
def checked_input_capture(tmp_path, project_snapshot_inputs, monkeypatch):
    """Record real captures of small inert inputs, without running any Lean code."""
    import threading

    from glitnir.lean import project_inspection, project_snapshot
    from glitnir.lean.checked_inputs import record
    from glitnir.lean.fingerprint import header_identity

    root, toolchain, source, artifact, setup = project_snapshot_inputs
    (root / "lakefile.toml").write_text('name = "demo"\n')
    monkeypatch.setattr(project_inspection, "_toolchain", lambda: toolchain)
    sequence = []

    def capture(cancel=None, lake=True):
        destination = tmp_path / f"capture-{len(sequence)}"
        destination.mkdir()
        sequence.append(destination)
        snapshot = project_snapshot.capture(
            destination,
            source,
            setup if lake else {**setup, "importArts": {}},
            toolchain,
            root if lake else None,
            threading.Event(),
        )
        return record(
            snapshot,
            source,
            header_identity(source.read_text()),
            text=source.read_text(),
            cancel=cancel,
        )

    return capture, {"project": root, "toolchain": toolchain}, source, artifact, setup


@pytest.fixture
def prepared_git_project(tmp_path, project_toolchain):
    """Build only test-owned Git dependencies, including a nested transitive one."""
    import json
    import subprocess

    from glitnir.lean.project_inspection import TOOLCHAIN

    toolchain = project_toolchain
    environment = {
        **os.environ,
        "LEAN_SYSROOT": str(toolchain),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": "/dev/null",
    }

    def run(arguments, root):
        return subprocess.run(
            arguments,
            cwd=root,
            env=environment,
            check=True,
            capture_output=True,
            timeout=180,
        ).stdout.decode()

    def repository(name, files):
        directory = tmp_path / (name + "-origin")
        directory.mkdir()
        for filename, contents in files.items():
            target = directory / filename
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(contents)
        run(["git", "init", "-b", "main"], directory)
        run(["git", "add", *files.keys()], directory)
        run(
            [
                "git",
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.invalid",
                "-c",
                "commit.gpgsign=false",
                "commit",
                "-m",
                "Prepare local dependency fixture",
            ],
            directory,
        )
        return directory, run(["git", "rev-parse", "HEAD"], directory).strip()

    leaf, leaf_rev = repository(
        "leaf",
        {
            "lakefile.toml": 'name = "leaf"\n[[lean_lib]]\nname = "Leaf"\n',
            "Leaf.lean": "def leafValue : Nat := 7\n",
        },
    )
    dep, dep_rev = repository(
        "dep",
        {
            "nested/lakefile.toml": (
                'name = "dep"\n[[require]]\nname = "leaf"\n'
                f'git = {json.dumps(str(leaf))}\nrev = "{leaf_rev}"\n'
                '[[lean_lib]]\nname = "Dep"\n'
            ),
            "nested/Dep.lean": "import Leaf\ndef depValue : Nat := leafValue\n",
        },
    )
    root = tmp_path / "project"
    root.mkdir()
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "example"\npackagesDir = "vendor"\n[[require]]\nname = "dep"\n'
        f'git = {json.dumps(str(dep))}\nrev = "{dep_rev}"\nsubDir = "nested"\n'
        '[[lean_lib]]\nname = "Example"\n'
    )
    (root / "Example.lean").write_text(
        "import Dep\ntheorem result : depValue = 7 := rfl\n"
    )
    run([str(toolchain / "bin/lake"), "--keep-toolchain", "build", "Example"], root)
    return root


@pytest.fixture
def compute_project(tmp_path):
    """A small prepared-project source tree for transport and isolation tests."""
    from glitnir.lean.project_inspection import TOOLCHAIN

    root = tmp_path / "project"
    root.mkdir()
    (root / "lakefile.toml").write_text(
        'name = "example"\n[[lean_lib]]\nname = "Example"\n'
    )
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lake-manifest.json").write_text('{"packages": []}\n')
    (root / "Example.lean").write_text("theorem sample : True := by trivial\n")
    (root / "Helper.lean").write_text("theorem helper : True := by trivial\n")
    return root


@pytest.fixture(autouse=True)
def artifact_store_test_space(request, monkeypatch):
    """Keep store unit tests independent of the host's changing free disk space.

    Disk-pressure cases override this sampler explicitly. Live checks continue
    to use the real filesystem reserve.
    """
    if request.node.path.name == "test_artifact_store.py":
        monkeypatch.setattr(
            "glitnir.lean.artifact_store._free_bytes",
            lambda _descriptor: (100 * 1024**3, 1024**4),
        )


@pytest.fixture
def patch_fingerprint(monkeypatch):
    """Return a function replacing `environment_fingerprint` where it is used.

    The service's checks and runs call it through `glitnir.service.preview` and
    `glitnir.service.runs`; the snapshot's `Fingerprints` calls it through
    `glitnir.preview.snapshot`. The fake gets the positional arguments only, not
    the `remote` keyword.
    """

    def patch(fake):
        def call(*args, **_remote):
            return fake(*args)

        patch_service_name(monkeypatch, "environment_fingerprint", call)
        monkeypatch.setattr(
            source_preview,
            "bind_checked_inputs",
            lambda preliminary, *a, **k: preliminary,
        )
        monkeypatch.setattr(preview_snapshot, "environment_fingerprint", call)

    return patch


# Environment fingerprints are SHA-256 digests; any other string matches nothing.
FP = "f" * 64
# The stable identity of a Lake environment whose provenance is unverified.
STABLE = "5" * 64


def unverified_environment(
    comparison: str = "match", stable: str = STABLE, unreadable: bool = False
) -> dict:
    """A Lake fingerprint as the core takes it: unknown, with a random digest.

    `comparison` is "match" (recorded inputs match their bytes), "changed"
    (one changed), "unrecorded" (no input map yet) or "timeout" (the
    comparison did not finish). The stable identity is `stable` throughout,
    so only the comparison tells them apart. `unreadable` adds a dependency
    whose git state could not be read.
    """
    import secrets

    verification = {
        "match": ("unverified", True),
        "changed": ("changed", False),
        "unrecorded": ("unverified", None),
        "timeout": ("unverified", None),
    }[comparison]
    return {
        "sha256": secrets.token_hex(32),
        "stable_sha256": stable,
        "unknown": True,
        "packages": (
            [{"name": "mathlib", "rev": "r", "reason": "git timed out"}]
            if unreadable
            else []
        ),
        "input_verification": {
            "status": verification[0],
            "message": "Lake build-input provenance is unverified.",
            "files": 1,
            "hashed_bytes": 0,
            "inputs_match": verification[1],
        },
        "input_map_sha256": "unrecorded" if comparison == "unrecorded" else "a" * 64,
    }


@pytest.fixture
def freshness_notebook(tmp_path):
    """A saved proof fixture with a known synthetic environment identity."""
    from glitnir.notebook.check_records import records_from_check, save_records

    source = tmp_path / "A.lean"
    text = "namespace A\ntheorem result : True := by\n  trivial\nend A\n"
    source.write_text(text)
    save_records(source, records_from_check(text, fake_result(sha(text)), FP))
    return source


def fake_result(sha):
    """A successful project-check result for the notebook whose hash is `sha`."""
    return {
        "status": "checked_snapshot",
        "source_sha256": sha,
        "environment_sha256": "e",
        "withheld": None,
        "message": "ok",
        "theorems": [
            {
                "name": "A.result",
                "status": "checked",
                "axioms": [],
                "start_line": 2,
                "end_line": 3,
                "proposition_sha256": "p",
            },
        ],
    }


def check_and_wait(service, sha):
    """Check the notebook with hash `sha` and wait for the check to end."""
    service.check(sha)
    settle(service)


VIEW_TEXT = (
    "import Demo.View\n\ndef c := 1\n-- @view circuit c using a, b\ndef d := 2\n"
)


def demo_provider():
    """A view provider for `circuit` views that draws nothing."""
    from glitnir.providers import ViewProvider

    return ViewProvider(
        name="demo",
        kinds=frozenset({"circuit"}),
        imports=(),
        preamble="",
        marker="m:",
        command=lambda kind, target, using: "",
    )


def drawn_view(service, cell: int, line: int) -> dict:
    """Ask for a view until its background drawing has ended; return the answer."""
    answer = service.view(cell, line)
    while answer.get("status") in ("drawing", "queued"):
        mine = answer["status"] == "drawing"
        settle(service)
        assert not service._views._view_worker.is_alive()
        # A queued view asks again once the drawing before it has ended.
        answer = service.view_job(answer["job"]) if mine else service.view(cell, line)
    return answer


def view_service(tmp_path: Path, monkeypatch, text=VIEW_TEXT, errors=None):
    """A preview service for a notebook of views with a demo provider."""
    from glitnir.service import preview as source_preview

    monkeypatch.setattr(
        source_preview,
        "load_providers",
        lambda: Providers({"circuit": demo_provider()}, {}, {}, errors or {}),
    )
    path = tmp_path / "A.lean"
    path.write_text(text)
    return SourcePreviewService(path)


EVIDENCE_TEXT = (
    "import Demo.Evidence\n\ndef M := 1\n"
    "-- @evidence simulate M (h := 1/100)\n-- @evidence iterate M\n"
)


def evidence_body(**changes):
    """A valid evidence body, with `changes` applied over it."""
    body = {
        "format": "glitnir.evidence/v1",
        "series": {"times": [0, 1], "values": [[0], [1]], "names": ["x"]},
        "provenance": [["solver", "demo"]],
        "finite": True,
    }
    return {**body, **changes}


def recording_evidence_provider(calls=None, **changes):
    """A `simulate` provider that appends its compute calls to `calls`."""
    from glitnir.providers import EvidenceProvider, EvidenceRequest

    def compute(request, payload):
        if calls is not None:
            calls.append(("compute", request, payload))
        return evidence_body()

    fields = {
        "name": "demo",
        "verbs": frozenset({"simulate"}),
        "imports": ("Demo.Evidence",),
        "preamble": "open Demo",
        "marker": "demoEvidence:",
        "parse": lambda verb, target, options: EvidenceRequest(
            verb, target, {"options": options}
        ),
        "command": lambda request: f"#demo_evidence {request.target}",
        "compute": compute,
        "unavailable": lambda: None,
        **changes,
    }
    return EvidenceProvider(**fields)


def evidence_service(tmp_path, monkeypatch, provider=None, runner=None):
    """A notebook with two evidence directives and a stand-in Lean runner."""
    from glitnir.service import preview as source_preview

    calls: list = []
    provider = provider or recording_evidence_provider(calls)

    def run(source, **options):
        calls.append(("lean", options))
        return {"payload": '{"x": 1}'}

    monkeypatch.setattr(
        source_preview,
        "load_providers",
        lambda: Providers({}, {"simulate": provider}, {}, {}),
    )
    for module in (source_preview, source_runs, preview_snapshot):
        monkeypatch.setattr(
            module, "environment_fingerprint", lambda *a, **k: {"sha256": FP}
        )
    monkeypatch.setattr(source_runs, "run_provider_lean", runner or run)
    path = tmp_path / "A.lean"
    path.write_text(EVIDENCE_TEXT)
    return SourcePreviewService(path), calls


def evidence_sha() -> str:
    """The hash of `EVIDENCE_TEXT`, the notebook `evidence_service` writes."""
    return hashlib.sha256(EVIDENCE_TEXT.encode()).hexdigest()


def run_evidence(service, line=4):
    """Run the evidence at `line` and wait; return the key of the run."""
    key = service.run_evidence(evidence_sha(), line)
    settle(service)
    assert not service._runs._evidence_worker.is_alive()
    return key


def evidence_card(service, line=4):
    """The evidence card at `line` in the service's snapshot."""
    return next(c for c in service.snapshot()["evidence"] if c["line"] == line)


def saved_failures(service):
    """The failed runs saved in the service's records, as a reader reads them."""
    from glitnir.notebook.check_records import load_records, saved_evidence_failures

    return saved_evidence_failures(load_records(service.path))


def asking_lean_every_time(monkeypatch):
    """Run Lean for every run, as separate previews would, keeping no output.

    For tests whose stand-in Lean answers the same input differently: they
    stand for runs in previews opened one after another, or for a project
    rebuilt between runs, where Lean's output is not kept from one to the next.
    """
    monkeypatch.setattr(source_runs, "_emission_key", lambda *args: None)


def view_cell(service, line: int = 4) -> int:
    """The cell of the view at `line` in the service's snapshot."""
    return next(v["cell"] for v in service.snapshot()["views"] if v["line"] == line)


def saved_drawings(path: Path) -> dict:
    """The drawings saved in the records beside the notebook at `path`."""
    from glitnir.notebook.check_records import load_records, saved_views

    return saved_views(load_records(path))


EXAMPLES = (
    "theorem a : True := True.intro\n"
    "example : True := trivial\n"
    "/-- doc -/\nexample (p : Prop) (h : p) : p := h\n"
)


def example_entries(text: str, tag: str = "_glitnir_example_") -> list[dict]:
    """Reader entries for `EXAMPLES`, as `ProjectRead.lean` reports them."""
    data = text.encode()
    second = data.index(b"example")
    doc = data.index(b"/-- doc")
    third = data.index(b"example", doc)
    return [
        {"name": "a", "start": 0, "end": second - 1},
        {
            "name": f"_private.M.0.{tag}{second}",
            "start": second,
            "end": doc - 1,
            "keyword": [second, second + 7],
        },
        {
            "name": f"_private.M.0.{tag}{third}",
            "start": doc,
            "end": len(data) - 1,
            "keyword": [third, third + 7],
        },
    ]


def edits_of(text, entries, unclaimed=(), tag="_glitnir_example_"):
    """The edits `example_edits` makes of `text` with the reader's report."""
    from glitnir.lean.examples import example_edits

    edits, kept = example_edits(text, entries, list(unclaimed), tag)
    assert kept == list(unclaimed)
    return edits


def claim_of(text, keyword, start=None, tag="_glitnir_example_"):
    """A reader entry claiming the `example` at byte offset `keyword`."""
    end = text.encode().find(b"\n", keyword)
    return {
        "name": f"_private.M.0.{tag}{keyword}",
        "start": keyword if start is None else start,
        "end": end if end > 0 else len(text.encode()),
        "keyword": [keyword, keyword + 7],
    }


@pytest.fixture
def pinned_checker_identity(monkeypatch):
    """Freeze checker input bytes for fingerprint-algorithm golden tests.

    The fixture is the identity on which the v5 pins were established. Real
    helper changes must invalidate saved checks without changing that algorithm.
    Other tests continue to verify the actual helper digests and invalidation.
    """
    import json

    from glitnir.lean.project_inspection import TOOLCHAIN

    identity = json.loads(
        (Path(__file__).parent / "fixtures/fingerprint-checker-v5.json").read_text()
    )
    identity["toolchain"] = TOOLCHAIN
    monkeypatch.setattr("glitnir.lean.fingerprint.checker_identity", lambda: identity)


@pytest.fixture
def proposition_display_project(tmp_path, project_toolchain):
    """Build an imported proposition, as a walkthrough's upstream project would."""
    return build_example_project(
        tmp_path / "project",
        project_toolchain,
        EXAMPLE_HELPER + "\ndef Imported (n : Nat) : Prop := n = n ∧ True\n",
    )


@pytest.fixture
def atlas() -> dict:
    """Return a minimal atlas with a non-extracted route."""
    return {
        "format": "glitnir.proof-atlas/v1",
        "commit": "a" * 40,
        "nodes": [
            {
                "id": key,
                "label": key,
                "statement": "result",
                "declarations": [],
                "goal": "Goal",
                "scope": "Scope",
                "role": "Role",
                "idea": "Idea",
                "difference": "Difference",
            }
            for key in ["result", "support"]
        ],
        "routes": [
            {
                "id": "lean",
                "label": "Lean argument",
                "root": "result",
                "supports": {"result": ["support"]},
            }
        ],
    }


@pytest.fixture
def walkthrough_example(tmp_path: Path) -> Path:
    """Copy the bundled source and sibling notebook without building originals."""
    source = (
        Path(__file__).resolve().parents[2]
        / "skills/glitnir-notebooks/assets/counter-example"
    )
    root = tmp_path / "example"
    shutil.copytree(source, root)
    return root


@pytest.fixture
def binder_wrapper_project(tmp_path: Path) -> Path:
    """Build a small project covering the newly supported forwarding shapes."""
    from glitnir.lean.project_inspection import TOOLCHAIN

    root = tmp_path / "binder-wrappers"
    root.mkdir()
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "binder_wrappers"\n[[lean_lib]]\nname = "Wrappers"\n'
    )
    (root / "Wrappers.lean").write_text(
        "namespace Source\n"
        "theorem strict ⦃n : Nat⦄ : n = n := rfl\n"
        "theorem grouped (n m : Nat) : n + m = n + m := rfl\n"
        "theorem dependent (n : Nat) (h : n = n) : n = n := h\n"
        "theorem generic {α : Type} [Inhabited α] (x : α) : x = x := rfl\n"
        "end Source\n"
        "namespace Walkthrough\n"
        "theorem strict ⦃n : Nat⦄ : n = n := by\n"
        "  exact Source.strict (n := n)\n"
        "theorem grouped (n m : Nat) : n + m = n + m := by\n"
        "  exact Source.grouped (n := n) (m := m)\n"
        "theorem dependent (n : Nat) (h : n = n) : n = n := by\n"
        "  exact Source.dependent (n := n) (h := h)\n"
        "theorem generic {α : Type} [Inhabited α] (x : α) : x = x := by\n"
        "  exact Source.generic (x := x)\n"
        "end Walkthrough\n"
    )
    return root


@pytest.fixture
def section_wrapper_project(tmp_path: Path, request) -> Path:
    """Provide real Lean declarations with scoped and unused type parameters."""
    from glitnir.lean.project_inspection import TOOLCHAIN

    universes = getattr(request, "param", False)
    root = tmp_path / ("section-universes" if universes else "section-wrappers")
    root.mkdir()
    (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "source").mkdir()
    (root / "source/lean-toolchain").write_text(TOOLCHAIN + "\n")
    (root / "lakefile.toml").write_text(
        'name = "section_wrappers"\n'
        'defaultTargets = ["Source", "Walkthrough"]\n'
        '[[lean_lib]]\nname = "Source"\nsrcDir = "source"\n'
        '[[lean_lib]]\nname = "Walkthrough"\n'
    )
    (root / "source/Source.lean").write_text(
        "namespace Source\nsection\nvariable {α β : Type}\n"
        "theorem map_length (f : α → β) (xs : List α) : "
        "(xs.map f).length = xs.length := by simp\n"
        "section\nvariable {γ : Type}\n"
        "theorem refl (x : α) : x = x := rfl\nend\nend\n"
        "theorem plain : True := trivial\nend Source\n"
    )
    (root / "Walkthrough.lean").write_text(
        "import Source\nnamespace Tutorial\nsection\n"
        "variable {α β : Type}\n"
        "theorem map_length (f : α → β) (xs : List α) : "
        "(xs.map f).length = xs.length := by\n"
        "  exact Source.map_length (f := f) (xs := xs)\n"
        "section\nvariable {γ : Type}\n"
        "theorem refl (x : α) : x = x := by\n  exact Source.refl (x := x)\nend\nend\n"
        "theorem plain : True := by\n  exact Source.plain\nend Tutorial\n"
    )
    if universes:
        for path in (root / "source/Source.lean", root / "Walkthrough.lean"):
            text = path.read_text().replace("Type", "Type u")
            text = text.replace("namespace Source\n", "namespace Source\nuniverse u\n")
            text = text.replace(
                "namespace Tutorial\n", "namespace Tutorial\nuniverse u\n"
            )
            path.write_text(text)
    return root


@pytest.fixture
def output_file_limits(monkeypatch):
    """Observe child resource changes without lowering pytest's own limits."""
    import resource

    def install(inherited):
        applied = []
        monkeypatch.setattr(resource, "getrlimit", lambda kind: inherited)
        monkeypatch.setattr(
            resource, "setrlimit", lambda kind, value: applied.append((kind, value))
        )
        return applied

    return install


@pytest.fixture
def observer_script(tmp_path, monkeypatch):
    """Exercise observer bounds with a real child and independently sized pipes."""
    import threading
    import time

    from glitnir.lean import observer

    children = []
    original = subprocess.Popen
    monkeypatch.setattr(observer, "OUTPUT_BYTES", 64)
    monkeypatch.setattr(observer, "awake", contextlib.nullcontext)

    def started(*args, **kwargs):
        child = original(*args, **kwargs)
        children.append((child, kwargs["stderr"]))
        return child

    monkeypatch.setattr(observer.subprocess, "Popen", started)

    def run(script, *, stdout_bytes=None, cancel_when=None, seconds=10):
        cancel = threading.Event()
        monkeypatch.setattr(
            observer,
            "confine",
            lambda *_args, **_kwargs: [sys.executable, "-I", "-c", script],
        )

        def on_poll():
            if cancel_when and children:
                if cancel_when in os.pread(children[-1][1].fileno(), 128, 0):
                    cancel.set()

        options = {} if stdout_bytes is None else {"stdout_bytes": stdout_bytes}
        try:
            return observer.run_observer(
                tmp_path,
                ["lean"],
                cwd=tmp_path,
                readable=[],
                writable=False,
                cancel=cancel,
                deadline=time.monotonic() + seconds,
                on_poll=on_poll,
                **options,
            )
        finally:
            assert all(child.returncode is not None for child, _ in children)

    return run, children


@pytest.fixture
def output_file_child():
    """Run the real preexec callback as an unprivileged process, never in pytest."""
    import subprocess
    import sys

    script = """import json,os,resource,subprocess
from functools import partial
from glitnir.lean.environment import set_output_file_limit
cap=65536
resource.setrlimit(resource.RLIMIT_FSIZE,(cap,cap))
if os.geteuid()==0:
    os.setgid(65534)
    os.setuid(65534)
result=subprocess.run(['/usr/bin/true'],preexec_fn=partial(set_output_file_limit,cap),check=True)
print(json.dumps({'uid':os.geteuid(),'child_status':result.returncode}))
"""

    def run():
        return subprocess.run(
            [sys.executable, "-c", script], capture_output=True, text=True, timeout=15
        )

    return run


@pytest.fixture
def paired_report_inputs(tmp_path, request, project_toolchain):
    """Compile different versions of one module against common immutable data."""
    import json
    import threading
    import time

    from glitnir.lean.axiom_report import REPORT_PROGRAM
    from glitnir.lean.observer import run_observer
    from glitnir.lean.project_checking import _isolate, _programs

    mode = request.param
    is_module = mode in ("module", "diamond")
    toolchain = project_toolchain
    reader, reporter, _ = _programs(tmp_path / "programs")
    oracle = reporter.parent / "LegacyProjectReport.lean"
    shutil.copyfile(
        Path(__file__).parent / "fixtures/reports/ForgeModule.lean",
        reporter.parent / "ForgeModule.lean",
    )
    common = REPORT_PROGRAM.read_bytes().split(b"def main (args : List String)")[0]
    oracle.write_bytes(
        common
        + (
            Path(__file__).parent / "fixtures/reports/LegacyProjectReport.lean"
        ).read_bytes()
    )
    artifacts = tmp_path / "artifacts"
    artifacts.mkdir()
    sources = tmp_path / "sources"
    sources.mkdir()

    def run(arguments, cwd, writable=False, stdout_bytes=None):
        readable = [toolchain, sources, reader.parent]
        if cwd != artifacts or not writable:
            readable.append(artifacts)
        if not writable:
            readable.extend(tmp_path.glob("*-isolated"))
        return run_observer(
            toolchain,
            ["lean", "-M4096", *arguments],
            cwd=cwd,
            readable=readable,
            writable=writable,
            cancel=threading.Event(),
            deadline=time.monotonic() + 120,
            **({"stdout_bytes": stdout_bytes} if stdout_bytes else {}),
        )

    def compile(source, directory, name, imports, is_module):
        source.parent.mkdir(parents=True, exist_ok=True)
        setup = source.with_suffix(".setup.json")
        setup.write_text(
            json.dumps(
                {
                    "name": name,
                    "isModule": is_module,
                    "importArts": imports,
                    "plugins": [],
                    "dynlibs": [],
                    "options": {},
                }
            )
        )
        run(
            [
                "--setup",
                str(setup),
                "-R",
                str(source.parent),
                "-o",
                str(directory / (name + ".olean")),
                str(source),
            ],
            directory,
            True,
        )

    if mode not in ("prelude", "unicode"):
        base = sources / "PairBase.lean"
        public = "public " if is_module else ""
        base.write_text(
            ("module\npublic import Init\n" if is_module else "")
            + f"namespace PairBase\n{public}axiom first : True\n"
            + f"{public}axiom second : True\nend PairBase\n"
            + (
                'initialize do IO.println "UNTRUSTED_INITIALIZER_RAN"\n'
                if mode == "initializer"
                else ""
            )
        )
        compile(base, artifacts, "PairBase", {}, is_module)
        data = [
            str(artifacts / ("PairBase" + suffix))
            for suffix in (
                (".olean", ".olean.server", ".olean.private")
                if is_module
                else (".olean",)
            )
        ]
        imports = {"PairBase": [data]}
        if is_module:
            imports["PairBase"].append(
                [
                    str(artifacts / ("PairBase" + suffix))
                    for suffix in (".ir.sig", ".ir")
                ]
            )
    else:
        imports = {}
    if mode == "diamond":
        for name, header in (
            ("Left", "public import PairBase"),
            ("Right", "import all PairBase"),
        ):
            source = sources / f"{name}.lean"
            source.write_text(
                f"module\n{header}\npublic def {name.lower()} : Nat := 1\n"
            )
            compile(source, artifacts, name, imports, True)
            imports[name] = [
                [
                    str(artifacts / (name + suffix))
                    for suffix in (".olean", ".olean.server", ".olean.private")
                ],
                [str(artifacts / (name + suffix)) for suffix in (".ir.sig", ".ir")],
            ]
    roots = []
    for label, number, axiom in (("reference", 1, "first"), ("candidate", 2, "second")):
        build = tmp_path / (label + "-build")
        build.mkdir()
        source = sources / label / "PairSubject.lean"
        source.parent.mkdir()
        if mode in ("prelude", "unicode"):
            name = "α" * 200 if mode == "unicode" else "picked"
            text = f"prelude\naxiom {name} : Sort {number}\n"
        elif is_module:
            text = (
                (
                    "module\npublic import Left\nmeta import Right\n"
                    "import all PairBase\n"
                    if mode == "diamond"
                    else "module\nimport all PairBase\n"
                )
                + "namespace Subject\n"
                + f"private def hidden : Nat := {number}\n"
                + "public def value : Nat := hidden\n"
                + f"public theorem picked : True := PairBase.{axiom}\nend Subject\n"
            )
        else:
            text = (
                "import Init\nimport PairBase\nnamespace Subject\n"
                + f"def value : Nat := {number}\n"
                + f"theorem picked : True := PairBase.{axiom}\nend Subject\n"
            )
        if mode == "mismatch" and label == "candidate":
            text = (
                "import Init\nnamespace Subject\ndef value : Nat := 2\n"
                "theorem picked : True := True.intro\nend Subject\n"
            )
        if mode == "large":
            text += 'def large : String := "' + ("x" * (8 * 1024**2 + 1024)) + '"\n'
        source.write_text(text)
        compile(source, build, "PairSubject", imports, is_module)
        isolated = tmp_path / (label + "-isolated")
        isolated.mkdir()
        for dependency in artifacts.iterdir():
            (isolated / dependency.name).symlink_to(dependency)
        _isolate(build, isolated, "PairSubject")
        roots.append(isolated)
    return roots, artifacts, reporter, oracle, run


@pytest.fixture
def reader_startup_oracle(tmp_path, project_toolchain):
    """Run pinned broad/current readers on identical readonly source/setup bytes."""
    import json
    import threading
    import time

    from glitnir.lean.observer import run_observer
    from glitnir.lean.project_checking import PROGRAMS
    from glitnir.lean.project_snapshot import SnapshotError

    programs = tmp_path / "programs"
    programs.mkdir()
    repository = Path(__file__).resolve().parents[2]
    baseline = programs / "Baseline.lean"
    baseline.write_bytes(
        subprocess.check_output(
            [
                "git",
                "show",
                "de2af9fff475135f25c1a3c8fa455a3803c84732:"
                "backend/src/glitnir/lean/ProjectRead.lean",
            ],
            cwd=repository,
            timeout=30,
        )
    )
    current = programs / "Current.lean"
    shutil.copyfile(PROGRAMS / "ProjectRead.lean", current)
    inputs = tmp_path / "inputs"
    inputs.mkdir()
    artifacts = inputs / "artifacts"
    artifacts.mkdir()
    source = inputs / "ReaderSubject.lean"
    setup = inputs / "setup.json"

    def compare(text, rest=None):
        source.write_text(text)
        if "import ReaderPlugin" in text:
            plugin = inputs / "ReaderPlugin.lean"
            plugin.write_text(
                "import Lean.Elab.Command\nimport Lean.Elab.Term\n"
                "open Lean Elab Term\n"
                "initialize marker : IO.Ref Nat ← IO.mkRef 7\n"
                'elab "initialTruth" : term => do\n'
                '  unless (← marker.get) == 7 do throwError "initializer missing"\n'
                "  return mkConst ``True\n"
            )
            assert (
                run_observer(
                    project_toolchain,
                    [
                        "lean",
                        "-M4096",
                        "-R",
                        str(inputs),
                        "-o",
                        str(artifacts / "ReaderPlugin.olean"),
                        str(plugin),
                    ],
                    cwd=artifacts,
                    readable=[project_toolchain, plugin],
                    writable=True,
                    cancel=threading.Event(),
                    deadline=time.monotonic() + 120,
                )
                == ""
            )
        setup.write_text(
            json.dumps(
                {
                    "name": "ReaderSubject",
                    "isModule": text.startswith("module\n"),
                    "importArts": {},
                    "plugins": [],
                    "dynlibs": [],
                    "options": {},
                }
            )
        )
        rows = []
        for program in (baseline, current):
            output = tmp_path / program.stem
            output.mkdir()
            report = output / "report.json"
            continuation = []
            if rest is not None:
                rest_file = inputs / "Rest.lean"
                rest_file.write_text(rest)
                continuation = [str(rest_file)]
            try:
                message = run_observer(
                    project_toolchain,
                    [
                        "lean",
                        "-M4096",
                        "--run",
                        str(program),
                        str(source),
                        str(setup),
                        str(artifacts),
                        "_glitnir_oracle_",
                        str(output / "ReaderSubject.olean"),
                        str(report),
                        *continuation,
                    ],
                    cwd=output,
                    readable=[project_toolchain, inputs, programs],
                    writable=True,
                    cancel=threading.Event(),
                    deadline=time.monotonic() + 120,
                )
            except SnapshotError as error:
                message = str(error)
            rows.append(
                {
                    "message": message,
                    "report": json.loads(report.read_text()) if report.exists() else {},
                    "module_files": {
                        path.name: path.read_bytes() for path in output.glob("*.olean*")
                    },
                }
            )
        return rows

    return compare
