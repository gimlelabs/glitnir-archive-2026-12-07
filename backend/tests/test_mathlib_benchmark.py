"""The opt-in benchmark rejects invalid comparisons and unsafe scratch roots."""

import copy
import json
import sys
import time
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest


def test_benchmark_requires_full_pinned_revisions(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """Branch names and shell-like values cannot enter checkout commands."""
    validate = mathlib_benchmark_script.revision
    assert validate("a" * 40) == "a" * 40
    for bad in ("main", "abc123", "../main", "a" * 39 + ";", "a" * 41):
        with pytest.raises(ValueError, match="40-character"):
            validate(bad)


def test_benchmark_private_directory_rejects_links_and_exposure(
    mathlib_benchmark_script: ModuleType, tmp_path: Path
) -> None:
    """A benchmark never treats a linked or shared location as private scratch."""
    private = tmp_path / "private"
    mathlib_benchmark_script.private_directory(private)
    assert private.stat().st_mode & 0o777 == 0o700
    link = tmp_path / "link"
    link.symlink_to(private, target_is_directory=True)
    with pytest.raises(ValueError, match="private directory"):
        mathlib_benchmark_script.private_directory(link)
    private.chmod(0o755)
    with pytest.raises(ValueError, match="private directory"):
        mathlib_benchmark_script.private_directory(private)


def _result() -> dict[str, Any]:
    """A complete warm check result, independent of helper implementation."""
    return {
        "status": "checked_snapshot",
        "source_sha256": (
            "9dcb85c6b95a7e4e85ead676ac93edca402b" "f07ae5225c7ff70e2e5c33fd0b82"
        ),
        "replay": "imports cached",
        "theorems": [
            {"name": name, "status": "checked"}
            for name in (
                "c_ring",
                "c_linarith",
                "c_normnum",
                "c_aesop",
                "c_ext",
                "c_positivity",
                "c_induction",
            )
        ],
        "input_map_identity": "a" * 64,
        "snapshot_bytes": 123,
        "settings": {"lean_memory_mb": 14336, "lean_thread_arguments": []},
        "reader_source_sha256": "b" * 64,
        "helper_sha256": {
            name: "b" * 64
            for name in ("ProjectRead.lean", "ProjectReport.lean", "ProjectReplay.lean")
        },
        "artifact_leases": [
            {"used_count": 123, "used_sha256": "d" * 64, "added_bytes": 0}
        ],
    }


def test_benchmark_accepts_identical_complete_checks(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """Portable input/report equality gates are explicit, not timing-dependent."""
    rows = [_result() for _ in range(4)]
    reports = [{"reference": {"constants": []}, "candidate": {"constants": []}}] * 4
    mathlib_benchmark_script.validate_comparison(rows, reports)


@pytest.mark.parametrize(
    "mutation",
    [
        "status",
        "axiom",
        "input",
        "replay",
        "helper",
        "missing_helper",
        "count",
        "report",
        "missing_report",
        "cold_store",
        "different_store",
        "settings",
        "missing_settings",
    ],
)
def test_benchmark_rejects_incomparable_work(
    mathlib_benchmark_script: ModuleType, mutation: str
) -> None:
    """A faster failed, different or incompletely checked workload cannot qualify."""
    rows = [_result() for _ in range(4)]
    reports = [copy.deepcopy({"reference": {}, "candidate": {}}) for _ in rows]
    if mutation == "status":
        rows[1]["status"] = "unavailable"
    elif mutation == "axiom":
        rows[1]["theorems"][0]["status"] = "admitted"
    elif mutation == "input":
        rows[1]["input_map_identity"] = "c" * 64
    elif mutation == "replay":
        rows[1]["replay"] = "full"
    elif mutation == "helper":
        rows[1]["helper_sha256"]["ProjectReplay.lean"] = "c" * 64
    elif mutation == "missing_helper":
        for row in rows:
            row["helper_sha256"].clear()
    elif mutation == "count":
        rows[1]["theorems"].pop()
    elif mutation == "missing_report":
        reports = [{} for _ in rows]
    elif mutation == "cold_store":
        for row in rows:
            row["artifact_leases"][0]["added_bytes"] = 1
    elif mutation == "different_store":
        rows[1]["artifact_leases"][0]["used_sha256"] = "e" * 64
    elif mutation == "settings":
        rows[1]["settings"]["lean_thread_arguments"] = ["-j1"]
    elif mutation == "missing_settings":
        for row in rows:
            row["settings"] = {}
    else:
        reports[1]["candidate"]["different"] = True
    with pytest.raises(ValueError):
        mathlib_benchmark_script.validate_comparison(rows, reports)


def test_benchmark_matching_bytes_do_not_upgrade_unknown_provenance(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """Unverified Lake provenance is preserved even when captured bytes match."""
    check = {"status": "unverified", "inputs_match": True}
    mathlib_benchmark_script.validate_verification(check)
    assert check["status"] == "unverified"
    for match in (False, None):
        with pytest.raises(ValueError):
            mathlib_benchmark_script.validate_verification(
                {**check, "inputs_match": match}
            )
    for status in ("matched", "changed", None):
        with pytest.raises(ValueError):
            mathlib_benchmark_script.validate_verification({**check, "status": status})


def test_benchmark_only_allows_an_explicit_source_bound_reader_change(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """An intentional reader change never relaxes reporter/replay byte equality."""
    rows = [_result() for _ in range(4)]
    reports = [{"reference": {}, "candidate": {}} for _ in rows]
    for row in (rows[1], rows[3]):
        row["helper_sha256"]["ProjectRead.lean"] = "c" * 64
        row["reader_source_sha256"] = "c" * 64
    with pytest.raises(ValueError):
        mathlib_benchmark_script.validate_comparison(rows, reports)
    mathlib_benchmark_script.validate_comparison(
        rows, reports, allow_reader_change=True
    )
    rows[1]["helper_sha256"]["ProjectReplay.lean"] = "c" * 64
    with pytest.raises(ValueError):
        mathlib_benchmark_script.validate_comparison(
            rows, reports, allow_reader_change=True
        )
    rows[1]["helper_sha256"]["ProjectReplay.lean"] = "b" * 64
    rows[1]["reader_source_sha256"] = "wrong"
    with pytest.raises(ValueError):
        mathlib_benchmark_script.validate_comparison(
            rows, reports, allow_reader_change=True
        )


def test_benchmark_command_failure_retains_bounded_diagnostics(
    mathlib_benchmark_script: ModuleType,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Preparation failures remain useful without dumping an unbounded log."""
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    log = tmp_path / "failure.log"
    (tmp_path / "report").mkdir()
    with pytest.raises(RuntimeError, match="Benchmark command failed") as failure:
        mathlib_benchmark_script.command(
            [sys.executable, "-c", "print('x' * 10000); raise SystemExit(7)"],
            tmp_path,
            log,
            time.monotonic() + 10,
            cwd=tmp_path,
        )
    assert len(str(failure.value)) < 6200
    receipt = json.loads(log.with_suffix(".json").read_text())
    assert receipt["returncode"] == 7
    assert receipt["leader_reaped"] is True
    assert json.loads((tmp_path / "report/failure-command.json").read_text()) == receipt


def test_benchmark_normalizes_locations_without_rewriting_semantics(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """A string literal containing the scratch path remains comparison evidence."""
    report = {
        "reference": {
            "modules": [
                ["Own", "/scratch/reference/Own.olean"],
                ["Nat", "/lean/Nat.olean"],
            ],
            "constants": [{"meaning": "/scratch/reference/Own.olean"}],
        }
    }
    before = copy.deepcopy(report)
    result = mathlib_benchmark_script.normalized(report, Path("/scratch"))
    assert result["reference"]["modules"][0][1] == "<check>/reference/Own.olean"
    assert result["reference"]["modules"][1][1] == "/lean/Nat.olean"
    assert result["reference"]["constants"] == report["reference"]["constants"]
    assert report == before


def test_benchmark_caps_log_files_and_reaps_noisy_commands(
    mathlib_benchmark_script: ModuleType,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A noisy command cannot consume the runner's reserved disk space."""
    monkeypatch.setattr(mathlib_benchmark_script, "MAX_LOG_BYTES", 1024)
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    log = tmp_path / "flood.log"
    with pytest.raises(RuntimeError, match="log cap"):
        mathlib_benchmark_script.command(
            [sys.executable, "-c", "import os; os.write(1, b'x' * 10000000)"],
            tmp_path,
            log,
            time.monotonic() + 10,
            cwd=tmp_path,
        )
    assert log.stat().st_size == 1024
    assert json.loads(log.with_suffix(".json").read_text())["leader_reaped"] is True


@pytest.mark.parametrize("leader_exits", [False, True])
def test_benchmark_command_reaps_leader_and_stops_descendants(
    mathlib_benchmark_script: ModuleType,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    leader_exits: bool,
) -> None:
    """A TERM-resistant descendant must release its lock after timeout cleanup."""
    fcntl = pytest.importorskip("fcntl")
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    child = (
        "import fcntl,pathlib,signal,time;"
        "signal.signal(signal.SIGTERM,signal.SIG_IGN);"
        "f=open('held.lock','w');fcntl.flock(f,fcntl.LOCK_EX);"
        "pathlib.Path('ready').touch();time.sleep(30)"
    )
    parent = (
        "import pathlib,subprocess,sys,time\n"
        f"subprocess.Popen([sys.executable,'-c',{child!r}])\n"
        "while not pathlib.Path('ready').exists(): time.sleep(0.01)\n"
        + ("" if leader_exits else "time.sleep(30)\n")
    )
    log = tmp_path / "deadline.log"

    def run() -> None:
        mathlib_benchmark_script.command(
            [sys.executable, "-c", parent],
            tmp_path,
            log,
            time.monotonic() + 2,
            cwd=tmp_path,
        )

    if leader_exits:
        run()
    else:
        with pytest.raises(RuntimeError, match="deadline"):
            run()
    assert (tmp_path / "ready").is_file(), "The descendant exercised cleanup"
    with (tmp_path / "held.lock").open() as released:
        # Kill delivery precedes scheduling; allow a bounded exit interval.
        until = time.monotonic() + 5
        while True:
            try:
                fcntl.flock(released, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() >= until:
                    raise
                time.sleep(0.01)
    assert json.loads(log.with_suffix(".json").read_text())["leader_reaped"] is True


def test_benchmark_reader_timings_are_diagnostic_and_bounded(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """Legacy readers omit timings; impossible durations cannot qualify."""
    validate = mathlib_benchmark_script.validate_reader_timings
    validate({}, 1.0)
    valid = {
        "main": 100,
        "before_header": 10,
        "header": 50,
        "commands": 30,
        "write": 10,
    }
    validate(valid, 1.0)
    for invalid in (
        {**valid, "header": -1},
        {**valid, "main": True},
        {**valid, "main": 99},
        {**valid, "extra": 0},
    ):
        with pytest.raises(ValueError):
            validate(invalid, 1.0)
    with pytest.raises(ValueError):
        validate(
            {
                "main": 1_000_000_000,
                "before_header": 0,
                "header": 1_000_000_000,
                "commands": 0,
                "write": 0,
            },
            0.1,
        )


def test_qualification_budget_reserves_host_memory_before_selecting_limits(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """A small host is refused, rather than clamped upward into overcommit."""
    gib = 1024**3
    select = mathlib_benchmark_script.worker_settings
    assert select({"memory_bytes": 32 * gib, "cpus": 4}) == {
        "lean_memory_mb": 14336,
        "lean_thread_arguments": ["-j2"],
    }
    assert select({"memory_bytes": 28 * gib, "cpus": 4})["lean_memory_mb"] == 12288
    assert select({"memory_bytes": 128 * gib, "cpus": 8})["lean_memory_mb"] == 16384
    for host in (
        {"memory_bytes": 10 * gib, "cpus": 4},
        {"memory_bytes": 16 * gib, "cpus": 4},
        {"memory_bytes": 27 * gib, "cpus": 4},
        {"memory_bytes": 32 * gib, "cpus": 2},
    ):
        with pytest.raises(RuntimeError):
            select(host)


def test_undersized_worker_host_fails_before_builds_or_cold_replay(
    mathlib_benchmark_script: ModuleType,
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """The observed 16 GiB failure becomes an early, durable capacity rejection."""
    module = mathlib_benchmark_script
    monkeypatch.setattr(module.sys, "platform", "linux")
    monkeypatch.setattr(
        module,
        "capacity",
        lambda _: {"free_bytes": 40 * 1024**3, "memory_bytes": 16 * 1024**3, "cpus": 4},
    )

    def unexpected_command(*args, **kwargs):
        pytest.fail("An undersized qualification host started a build or check")

    monkeypatch.setattr(module, "command", unexpected_command)
    with pytest.raises(RuntimeError, match="28 GiB"):
        module.orchestrate(tmp_path, "a" * 40, "b" * 40, qualify_workers=True)
    receipt = json.loads((tmp_path / "report/worker-qualification.json").read_text())
    assert receipt["status"] == "failed"
    assert receipt["stage"] == "capacity_preflight"
    assert receipt["batches"] == []
    assert receipt["host"]["memory_bytes"] == 16 * 1024**3
    assert not list((tmp_path / "revisions").iterdir())


def test_ordinary_comparison_still_accepts_the_standard_host(
    mathlib_benchmark_script: ModuleType,
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """The two-worker policy cannot disable the independent one-worker benchmark."""
    module = mathlib_benchmark_script
    monkeypatch.setattr(module.sys, "platform", "linux")
    monkeypatch.setattr(
        module,
        "capacity",
        lambda _: {"free_bytes": 40 * 1024**3, "memory_bytes": 16 * 1024**3, "cpus": 4},
    )

    def started(*args, **kwargs):
        raise RuntimeError("ordinary comparison started")

    monkeypatch.setattr(module, "command", started)
    with pytest.raises(RuntimeError, match="ordinary comparison started"):
        module.orchestrate(tmp_path, "a" * 40, "b" * 40)
    assert not (tmp_path / "report/worker-qualification.json").exists()


def test_qualification_requires_all_named_checked_theorems(
    mathlib_benchmark_script: ModuleType,
) -> None:
    """Counts alone cannot hide a missing, repeated or admitted own theorem."""
    source = "b65bc83085d1c40691c3ee44f9e011039b33884952e2abe8626907428477b1c7"
    result = {
        "status": "checked_snapshot",
        "source_sha256": source,
        "theorems": [
            {"name": f"polynomial_{i:02}", "status": "checked"} for i in range(12)
        ],
    }
    check = mathlib_benchmark_script.require_checked
    check(result, "MathlibProofHeavy")
    missing = copy.deepcopy(result)
    missing["theorems"][0]["name"] = "polynomial_01"
    with pytest.raises(ValueError):
        check(missing, "MathlibProofHeavy")
    admitted = copy.deepcopy(result)
    admitted["theorems"][4]["status"] = "admitted"
    with pytest.raises(ValueError):
        check(admitted, "MathlibProofHeavy")
    with pytest.raises(ValueError):
        check({**result, "source_sha256": "0" * 64}, "MathlibProofHeavy")


def test_worker_phase_environments_isolate_temporary_slots_and_remove_authority(
    mathlib_benchmark_script: ModuleType,
    tmp_path: Path,
) -> None:
    """Two lanes share caches, but never temp slots, output paths or capabilities."""
    base = {
        "GLITNIR_SERVER_TOKEN": "do-not-pass",
        "GLITNIR_EXECUTION_BACKEND": "remote",
    }
    settings = {"lean_memory_mb": 6144, "lean_thread_arguments": ["-j2"]}
    first = mathlib_benchmark_script.phase_environment(
        tmp_path, "heavy-concurrent-1", base, settings
    )
    second = mathlib_benchmark_script.phase_environment(
        tmp_path, "heavy-concurrent-2", base, settings
    )
    assert first["TMPDIR"] != second["TMPDIR"]
    assert first["XDG_CACHE_HOME"] == second["XDG_CACHE_HOME"]
    assert first["GLITNIR_MEMORY_LIMIT_MB"] == "6144"
    assert first["GLITNIR_LEAN_THREADS"] == "2"
    assert "GLITNIR_SERVER_TOKEN" not in first
    assert "GLITNIR_EXECUTION_BACKEND" not in first
    assert base["GLITNIR_SERVER_TOKEN"] == "do-not-pass"
    with pytest.raises(ValueError):
        mathlib_benchmark_script.phase_environment(tmp_path, "../../escape", base)
