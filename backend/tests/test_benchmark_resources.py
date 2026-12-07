"""Process-tree diagnostics stay bounded, birth-aware and observation-only."""

import pytest


def test_process_sampler_tracks_reparenting_without_cpu_double_count(
    benchmark_resources_script, proc_table
):
    """Only owned own-CPU counters count, including previously seen orphans."""
    root, write = proc_table
    write(
        [
            dict(
                pid=10, parent=1, start=100, user=10, system=2, pages=2, name="python"
            ),
            dict(pid=11, parent=10, start=101, user=20, system=3, pages=3),
            dict(pid=20, parent=1, start=200, user=99999, pages=9000),
        ]
    )
    sampler = benchmark_resources_script.LinuxProcessTree(
        10, proc_root=root, page_size=4096, ticks_per_second=100
    )
    sampler.sample(force=True)
    write(
        [
            dict(pid=11, parent=1, start=101, user=40, system=5, pages=3),
            dict(pid=12, parent=11, start=102, user=5, system=2, pages=1),
            dict(pid=20, parent=1, start=200, user=99999, pages=9000),
        ]
    )
    sampler.sample(force=True)
    write(
        [
            dict(pid=10, parent=1, start=999, user=99999, pages=9000),
            dict(pid=12, parent=1, start=102, user=15, system=4, pages=1),
        ]
    )
    sampler.sample(force=True)
    result = sampler.summary()
    assert result["root_identity_bound"] is True
    assert result["observed_processes"] == 3
    assert result["observed_cpu_s"] == pytest.approx(0.64)
    assert result["observed_lean_cpu_s"] == pytest.approx(0.64)
    assert result["sampled_max_rss_sum_bytes"] == 5 * 4096
    assert result["sampled_max_lean_processes"] == 2
    assert result["remaining_observed_descendants"] == 1
    write([])
    assert sampler.summary()["remaining_observed_descendants"] == 0


def test_process_sampler_refuses_a_reused_root_and_its_new_children(
    benchmark_resources_script, proc_table
):
    """A PID match cannot turn an unrelated process family into owned data."""
    root, write = proc_table
    write([dict(pid=10, parent=1, start=100, name="python")])
    sampler = benchmark_resources_script.LinuxProcessTree(10, proc_root=root)
    write(
        [
            dict(pid=10, parent=1, start=999, user=99999, pages=999),
            dict(pid=11, parent=10, start=1000, user=99999, pages=999),
        ]
    )
    sampler.sample(force=True)
    assert sampler.summary()["observed_processes"] == 1
    assert sampler.summary()["observed_cpu_s"] == 0


def test_process_sampler_does_not_count_an_unreadable_known_child_as_gone(
    benchmark_resources_script, proc_table
):
    """Unknown final child state cannot become a successful cleanup receipt."""
    root, write = proc_table
    write([dict(pid=10, parent=1, start=100), dict(pid=11, parent=10, start=101)])
    sampler = benchmark_resources_script.LinuxProcessTree(10, proc_root=root)
    sampler.sample(force=True)
    (root / "11/stat").write_text("11 (truncated) S 10\n")
    assert sampler.summary()["unresolved_observed_descendants"] == 1
    write([dict(pid=10, parent=1, start=100)])
    assert sampler.summary()["unresolved_observed_descendants"] == 0


def test_process_sampler_bounds_retained_identities(
    benchmark_resources_script, proc_table
):
    """Short-lived children cannot create an unbounded retained CPU ledger."""
    root, write = proc_table
    write([dict(pid=10, parent=1, start=100)])
    sampler = benchmark_resources_script.LinuxProcessTree(
        10, proc_root=root, max_seen=2
    )
    write([dict(pid=10, parent=1, start=100), dict(pid=11, parent=10, start=101)])
    sampler.sample(force=True)
    write([dict(pid=10, parent=1, start=100), dict(pid=12, parent=10, start=102)])
    with pytest.raises(RuntimeError, match="identity limit"):
        sampler.sample(force=True)


def test_process_stat_names_and_truncated_rows(benchmark_resources_script, proc_table):
    """Spaces and closing parentheses in comm cannot shift numeric fields."""
    root, write = proc_table
    write([dict(pid=10, parent=1, start=100, name="a ) b ( c", user=4, system=3)])
    sampler = benchmark_resources_script.LinuxProcessTree(10, proc_root=root)
    sampler.sample(force=True)
    assert sampler.summary()["root_identity_bound"] is True
    (root / "10/stat").write_text("10 (truncated) S 1\n")
    sampler.sample(force=True)
    assert sampler.summary()["read_errors"] > 0


def test_linux_process_sampler_observes_real_cpu_and_resident_pages(
    benchmark_resources_script,
):
    """Real kernel counters catch a shared indexing mistake in synthetic tables."""
    import selectors
    import subprocess
    import sys

    if sys.platform != "linux":
        pytest.skip("Real process accounting requires Linux procfs")
    code = (
        "import time\n"
        "data=bytearray(b'x'*16777216)\n"
        "print('ready',flush=True)\n"
        "input()\n"
        "until=time.process_time()+0.4\n"
        "while time.process_time()<until: pass\n"
        "print('done',flush=True)\n"
        "input()\n"
    )
    with subprocess.Popen(
        [sys.executable, "-c", code],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        bufsize=0,
    ) as process:
        try:
            sampler = benchmark_resources_script.LinuxProcessTree(process.pid)
            with selectors.DefaultSelector() as selector:
                selector.register(process.stdout, selectors.EVENT_READ)
                assert selector.select(10)
                assert process.stdout.readline().strip() == b"ready"
                process.stdin.write(b"go\n")
                process.stdin.flush()
                assert selector.select(10)
                assert process.stdout.readline().strip() == b"done"
            sampler.sample(force=True)
            observed = sampler.summary()
            assert observed["root_identity_bound"] is True
            assert observed["observed_cpu_s"] >= 0.25
            assert observed["sampled_max_rss_sum_bytes"] >= 16777216
        finally:
            try:
                process.communicate(b"\n", timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.communicate(timeout=5)
