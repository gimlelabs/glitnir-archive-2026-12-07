"""Scratch acceptance observes process-exit cleanup without hiding real leaks."""

import json
import os
import sys
import time
from pathlib import Path
from types import ModuleType

import pytest


@pytest.mark.parametrize("concurrent", [False, True])
def test_batches_measure_persistent_scratch_after_worker_exit(
    mathlib_benchmark_script: ModuleType,
    benchmark_batch_root: Path,
    concurrent: bool,
) -> None:
    """The real process-lifetime scratch helper cleans up before parent inventory."""
    module = mathlib_benchmark_script
    root = benchmark_batch_root
    phases = module.QUALIFICATION_PHASES[2 if concurrent else 0 :][:2]
    code = (
        "import json, os\n"
        "from pathlib import Path\n"
        "from glitnir.lean.scratch import persistent_scratch_directory\n"
        "scratch = persistent_scratch_directory('glitnir-seccomp-')\n"
        "Path('before-' + Path(os.environ['TMPDIR']).name).write_text(\n"
        "    json.dumps([scratch.name]))\n"
    )
    jobs = [
        (
            phase,
            [sys.executable, "-c", code],
            module.phase_environment(root, phase, dict(os.environ)),
        )
        for phase in phases
    ]
    batch = module.run_batch(
        jobs, root, time.monotonic() + 10, cwd=root, concurrent=concurrent
    )
    assert batch["status"] == "completed"
    for phase, receipt in zip(phases, batch["commands"]):
        assert json.loads((root / f"before-{phase}").read_text())
        assert receipt["leader_reaped"] is True
        assert receipt["post_reap_scratch"] == {
            "root": f"tmp/{phase}",
            "remaining_directories": [],
            "error": None,
        }
        assert receipt == json.loads(
            (root / f"report/{phase}-command.json").read_text()
        )


@pytest.mark.parametrize(
    ("case", "code", "error"),
    [
        ("leftover", "(root / 'left-behind').mkdir()", "scratch"),
        ("missing", "root.rmdir()", "scratch"),
        (
            "replaced",
            "(root / 'left-behind').mkdir(); "
            "root.rename(root.with_name(root.name + '-old')); root.mkdir()",
            "scratch",
        ),
        ("unreadable", "root.chmod(0)", "scratch"),
        ("symlink", "root.rmdir(); root.symlink_to(root.parent)", "scratch"),
        ("dangling", "(root / 'dangling').symlink_to(root / 'missing')", "scratch"),
        ("failed", "raise SystemExit(7)", "command failed"),
        (
            "failed_leftover",
            "(root / 'left-behind').mkdir(); raise SystemExit(7)",
            "command failed",
        ),
        ("failed_missing", "root.rmdir(); raise SystemExit(7)", "command failed"),
        ("deadline", "(root / 'left-behind').mkdir(); time.sleep(30)", "deadline"),
    ],
)
def test_failed_commands_retain_post_exit_scratch_evidence(
    mathlib_benchmark_script: ModuleType,
    benchmark_batch_root: Path,
    case: str,
    code: str,
    error: str,
) -> None:
    """Missing/unreadable roots fail closed; failures keep their original receipts."""
    module = mathlib_benchmark_script
    root = benchmark_batch_root
    phase = "heavy-sequential-1"
    environment = module.phase_environment(root, phase, dict(os.environ))
    temporary = Path(environment["TMPDIR"])
    script = (
        "import os, time\nfrom pathlib import Path\n"
        "root = Path(os.environ['TMPDIR'])\n" + code
    )
    try:
        with pytest.raises(RuntimeError, match=error):
            module.command(
                [sys.executable, "-c", script],
                root,
                root / f"logs/{phase}.log",
                time.monotonic() + (0.5 if case == "deadline" else 10),
                cwd=root,
                environment=environment,
                scratch_root=temporary,
            )
        receipt = json.loads((root / f"report/{phase}-command.json").read_text())
        assert receipt["leader_reaped"] is True
        scratch = receipt["post_reap_scratch"]
        assert scratch["root"] == f"tmp/{phase}"
        if case in ("missing", "unreadable", "symlink", "failed_missing", "replaced"):
            assert scratch["remaining_directories"] is None
            assert scratch["error"]
        else:
            assert scratch["error"] is None
            expected = (
                []
                if case == "failed"
                else ["dangling" if case == "dangling" else "left-behind"]
            )
            assert scratch["remaining_directories"] == expected
        if case.startswith("failed"):
            assert receipt["returncode"] == 7
        if case == "replaced":
            assert (
                temporary.with_name(temporary.name + "-old") / "left-behind"
            ).is_dir()
        if case in ("leftover", "failed_leftover", "deadline"):
            assert (temporary / "left-behind").is_dir(), "Never sweep before measuring"
    finally:
        if case == "unreadable":
            temporary.chmod(0o700)


def test_failed_batch_retains_cancelled_peers_scratch_inventory(
    mathlib_benchmark_script: ModuleType,
    benchmark_batch_root: Path,
) -> None:
    """Peer cancellation retains scratch evidence and the failed verdict."""
    module = mathlib_benchmark_script
    root = benchmark_batch_root
    first, second = module.QUALIFICATION_PHASES[2:]
    failed = (
        "from pathlib import Path\nimport time\n"
        "while not Path('peer-ready').exists(): time.sleep(0.01)\n"
        "raise SystemExit(7)\n"
    )
    peer = (
        "from pathlib import Path\nimport os,time\n"
        "(Path(os.environ['TMPDIR']) / 'left-behind').mkdir()\n"
        "Path('peer-ready').touch()\ntime.sleep(30)\n"
    )
    jobs = [
        (
            phase,
            [sys.executable, "-c", code],
            module.phase_environment(root, phase, dict(os.environ)),
        )
        for phase, code in ((first, failed), (second, peer))
    ]
    with pytest.raises(RuntimeError, match="command failed"):
        module.run_batch(jobs, root, time.monotonic() + 10, cwd=root, concurrent=True)
    batch = json.loads((root / "report/concurrent-batch.json").read_text())
    assert batch["status"] == "failed"
    assert all(c["leader_reaped"] for c in batch["commands"])
    assert batch["commands"][0]["returncode"] == 7
    cancelled = batch["commands"][1]
    assert cancelled["cancelled_by_batch"] is True
    assert cancelled["post_reap_scratch"] == {
        "root": f"tmp/{second}",
        "remaining_directories": ["left-behind"],
        "error": None,
    }
