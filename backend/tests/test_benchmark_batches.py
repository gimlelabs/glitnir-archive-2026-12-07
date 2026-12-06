"""Concurrent rehearsal commands stop together and use comparable boundaries."""

import json
import sys
import time

import pytest


def test_failed_lane_stops_and_reaps_its_peer(
    mathlib_benchmark_script, benchmark_batch_root, monkeypatch
):
    """The failure is delivered before executor shutdown waits for its peer."""
    root = benchmark_batch_root
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    failed = (
        "from pathlib import Path\nimport time\n"
        "while not Path('peer-ready').exists(): time.sleep(0.01)\n"
        "raise SystemExit(7)\n"
    )
    peer = (
        "from pathlib import Path; import time; "
        "Path('peer-ready').touch(); time.sleep(30)"
    )
    jobs = [
        ("failed", [sys.executable, "-c", failed], None),
        ("peer", [sys.executable, "-c", peer], None),
    ]
    with pytest.raises(RuntimeError, match="command failed"):
        mathlib_benchmark_script.run_batch(
            jobs, root, time.monotonic() + 10, cwd=root, concurrent=True
        )
    receipts = [
        json.loads((root / f"logs/{name}.json").read_text()) for name, _, _ in jobs
    ]
    assert all(receipt["leader_reaped"] for receipt in receipts)
    assert receipts[1]["cancelled_by_batch"] is True
    assert (
        json.loads((root / "report/concurrent-batch.json").read_text())["status"]
        == "failed"
    )


def test_interruption_stops_both_running_lanes(
    mathlib_benchmark_script, benchmark_batch_root, monkeypatch
):
    """A KeyboardInterrupt sets stop while the executor is still inside its scope."""
    root = benchmark_batch_root
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    jobs = [
        (
            name,
            [
                sys.executable,
                "-c",
                "from pathlib import Path; import time; "
                f"Path('{name}').touch(); time.sleep(30)",
            ],
            None,
        )
        for name in ("one", "two")
    ]

    def interrupted(_futures):
        deadline = time.monotonic() + 5
        while not all((root / name).exists() for name, _, _ in jobs):
            assert time.monotonic() < deadline
            time.sleep(0.01)
        raise KeyboardInterrupt("test stop")

    monkeypatch.setattr(mathlib_benchmark_script, "as_completed", interrupted)
    with pytest.raises(KeyboardInterrupt, match="test stop"):
        mathlib_benchmark_script.run_batch(
            jobs, root, time.monotonic() + 10, cwd=root, concurrent=True
        )
    for name, _, _ in jobs:
        receipt = json.loads((root / f"logs/{name}.json").read_text())
        assert receipt["leader_reaped"] is True
        assert receipt["cancelled_by_batch"] is True


def test_batch_boundaries_show_serial_order_and_real_parallel_overlap(
    mathlib_benchmark_script, benchmark_batch_root, monkeypatch
):
    """Both modes measure launch through reaping; the concurrent jobs overlap."""
    root = benchmark_batch_root
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    serial = [
        (f"serial-{i}", [sys.executable, "-c", "import time; time.sleep(0.05)"], None)
        for i in range(2)
    ]
    before = mathlib_benchmark_script.run_batch(
        serial, root, time.monotonic() + 10, cwd=root, concurrent=False
    )
    assert before["status"] == "completed"
    first, second = before["commands"]
    assert first["reaped_offset_s"] <= second["launch_offset_s"]
    parallel = []
    for name, other in (("one", "two"), ("two", "one")):
        code = (
            f"from pathlib import Path\nimport time\nPath('{name}-ready').touch()\n"
            f"while not Path('{other}-ready').exists(): time.sleep(0.01)\n"
        )
        parallel.append((f"parallel-{name}", [sys.executable, "-c", code], None))
    after = mathlib_benchmark_script.run_batch(
        parallel, root, time.monotonic() + 10, cwd=root, concurrent=True
    )
    assert after["status"] == "completed"
    first, second = after["commands"]
    assert max(first["launch_offset_s"], second["launch_offset_s"]) < min(
        first["reaped_offset_s"], second["reaped_offset_s"]
    )


def test_memory_floor_aborts_started_lanes_with_partial_receipts(
    mathlib_benchmark_script, benchmark_batch_root, monkeypatch
):
    """Host resource failure still leaves both started commands reaped and recorded."""
    root = benchmark_batch_root

    def capacity(_root):
        if (root / "trip").exists():
            raise RuntimeError("test memory floor")
        return {"free_bytes": 20 * 1024**3}

    monkeypatch.setattr(mathlib_benchmark_script, "capacity", capacity)
    jobs = []
    for name, other in (("one", "two"), ("two", "one")):
        code = (
            f"from pathlib import Path\nimport time\nPath('{name}').touch()\n"
            f"while not Path('{other}').exists(): time.sleep(0.01)\n"
            "Path('trip').touch()\ntime.sleep(30)\n"
        )
        jobs.append((name, [sys.executable, "-c", code], None))
    with pytest.raises(RuntimeError, match="memory floor"):
        mathlib_benchmark_script.run_batch(
            jobs, root, time.monotonic() + 10, cwd=root, concurrent=True
        )
    batch = json.loads((root / "report/concurrent-batch.json").read_text())
    assert batch["status"] == "failed"
    assert len(batch["commands"]) == 2
    assert all(receipt["leader_reaped"] for receipt in batch["commands"])


def test_failed_second_submission_stops_the_already_started_lane(
    mathlib_benchmark_script, benchmark_batch_root, monkeypatch
):
    """Submission failure is inside the same stop-before-shutdown boundary."""
    root = benchmark_batch_root
    monkeypatch.setattr(
        mathlib_benchmark_script, "capacity", lambda _: {"free_bytes": 20 * 1024**3}
    )
    executor = mathlib_benchmark_script.ThreadPoolExecutor

    class FailedSubmission(executor):
        """Reject the second launch after the first command is visibly running."""

        def submit(self, function, *args, **kwargs):
            if getattr(self, "submitted", False):
                deadline = time.monotonic() + 5
                while not (root / "running").exists():
                    assert time.monotonic() < deadline
                    time.sleep(0.01)
                raise RuntimeError("test submission failure")
            self.submitted = True
            return super().submit(function, *args, **kwargs)

    monkeypatch.setattr(
        mathlib_benchmark_script, "ThreadPoolExecutor", FailedSubmission
    )
    code = (
        "from pathlib import Path; import time; Path('running').touch(); time.sleep(30)"
    )
    jobs = [(name, [sys.executable, "-c", code], None) for name in ("one", "two")]
    with pytest.raises(RuntimeError, match="submission failure"):
        mathlib_benchmark_script.run_batch(
            jobs, root, time.monotonic() + 10, cwd=root, concurrent=True
        )
    receipt = json.loads((root / "logs/one.json").read_text())
    assert receipt["leader_reaped"] is True
    assert receipt["cancelled_by_batch"] is True
    batch = json.loads((root / "report/concurrent-batch.json").read_text())
    assert batch["status"] == "failed"
    assert len(batch["commands"]) == 1
