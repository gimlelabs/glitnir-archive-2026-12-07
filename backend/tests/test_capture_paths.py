"""Pinned capture parents keep byte reads safe while avoiding repeated walks."""

import errno
import os
import threading

import pytest

from glitnir.lean import project_snapshot as capture


def test_sibling_reads_reuse_directory_opens(snapshot_paths, monkeypatch):
    """Many sibling files need one ancestor walk, rather than one per file."""
    paths, parent, _ = snapshot_paths
    opened = []
    original = os.open

    def observe(path, flags, *args, **kwargs):
        opened.append(bool(flags & os.O_DIRECTORY))
        return original(path, flags, *args, **kwargs)

    monkeypatch.setattr(capture.os, "open", observe)
    for _ in range(20):
        with os.fdopen(paths.open(parent / "first"), "rb") as stream:
            assert stream.read() == b"first"
    paths.verify()
    assert sum(opened) <= len(parent.parts)
    assert opened.count(False) == 20


@pytest.mark.parametrize("replacement", ["directory", "symlink"])
def test_cached_parent_replacement_is_refused(snapshot_paths, replacement):
    """An open old directory must not hide a changed live path at publication."""
    paths, parent, _ = snapshot_paths
    os.close(paths.open(parent / "first"))
    moved = parent.with_name("moved")
    parent.rename(moved)
    if replacement == "symlink":
        parent.symlink_to(moved, target_is_directory=True)
    else:
        parent.mkdir()
        (parent / "second").write_bytes(b"second")
    with pytest.raises((capture.SnapshotError, OSError)):
        os.close(paths.open(parent / "second"))
        paths.verify()


def test_eviction_keeps_parent_identity(snapshot_paths, monkeypatch):
    """Reopening an evicted parent rejects a new inode at the same path."""
    paths, parent, _ = snapshot_paths
    monkeypatch.setattr(capture, "MAX_CAPTURE_OPEN_DIRECTORIES", 2)
    os.close(paths.open(parent / "first"))
    for number in range(4):
        other = parent.parent / f"other-{number}"
        other.mkdir()
        (other / "file").write_bytes(b"other")
        os.close(paths.open(other / "file"))
        assert len(paths._fds) <= 2
    parent.rename(parent.with_name("moved"))
    parent.mkdir()
    (parent / "first").write_bytes(b"first")
    with pytest.raises(capture.SnapshotError, match="directory"):
        os.close(paths.open(parent / "first"))


def test_unchanged_tree_verifies_after_eviction(snapshot_paths, monkeypatch):
    """The final pass can reopen evicted ancestors without a false mismatch."""
    paths, parent, _ = snapshot_paths
    monkeypatch.setattr(capture, "MAX_CAPTURE_OPEN_DIRECTORIES", 2)
    for number in range(12):
        nested = parent / str(number) / "nested"
        nested.mkdir(parents=True)
        (nested / "file").write_bytes(b"data")
        os.close(paths.open(nested / "file"))
    paths.verify()
    assert len(paths._fds) <= 2


@pytest.mark.parametrize("failure", ["capture", "verify"])
def test_capture_failure_releases_pinned_handles(
    tmp_path, project_snapshot_inputs, monkeypatch, failure
):
    """The capture wrapper unwinds cached handles on work or final-pass errors."""
    root, toolchain, source, artifact, setup = project_snapshot_inputs
    original = capture._CapturePaths.open
    held = set()

    def observe(paths, path):
        fd = original(paths, path)
        held.update(paths._fds.values())
        return fd

    def fail(*args, **kwargs):
        raise capture.SnapshotError("injected failure")

    monkeypatch.setattr(capture._CapturePaths, "open", observe)
    if failure == "capture":
        monkeypatch.setattr(capture, "_store_file", fail)
    else:
        monkeypatch.setattr(capture._CapturePaths, "verify", fail)
    with pytest.raises(capture.SnapshotError, match="injected failure"):
        capture.capture(
            tmp_path / "snapshot", source, setup, toolchain, root, threading.Event()
        )
    assert held
    for fd in held:
        with pytest.raises(OSError) as error:
            os.fstat(fd)
        assert error.value.errno == errno.EBADF


@pytest.mark.parametrize("kind", ["link", "fifo", "directory"])
def test_pinned_input_refuses_nonregular_leaf(snapshot_paths, tmp_path, kind):
    """No-follow/nonblocking opens retain regular-file validation."""
    paths, parent, _ = snapshot_paths
    leaf = parent / "unsafe"
    if kind == "link":
        leaf.symlink_to(parent / "first")
    elif kind == "fifo":
        os.mkfifo(leaf)
    else:
        leaf.mkdir()
    with pytest.raises((capture.SnapshotError, OSError)):
        capture._hash_file(leaf, max_bytes=100, paths=paths)


def test_directory_symlink_is_refused_before_read(snapshot_paths):
    """An initially linked ancestor is never followed by the pinned walker."""
    paths, parent, _ = snapshot_paths
    link = parent.parent / "link"
    link.symlink_to(parent, target_is_directory=True)
    with pytest.raises(OSError):
        os.close(paths.open(link / "first"))


def test_parent_swapped_during_open_is_refused(snapshot_paths, monkeypatch):
    """The descriptor and live binding must agree before it enters the cache."""
    paths, parent, _ = snapshot_paths
    original = os.open

    def swap(path, flags, *args, **kwargs):
        fd = original(path, flags, *args, **kwargs)
        if path == parent.name and flags & os.O_DIRECTORY:
            parent.rename(parent.with_name("moved"))
            parent.mkdir()
        return fd

    monkeypatch.setattr(capture.os, "open", swap)
    with pytest.raises(capture.SnapshotError, match="directory"):
        os.close(paths.open(parent / "first"))


@pytest.mark.parametrize("when", ["read", "verify"])
def test_pinned_walk_honors_cancel(snapshot_paths, when):
    """Cached hits and final revalidation both honor Stop."""
    paths, parent, cancel = snapshot_paths
    os.close(paths.open(parent / "first"))
    cancel.set()
    with pytest.raises(capture.SnapshotError, match="cancelled"):
        if when == "read":
            os.close(paths.open(parent / "first"))
        else:
            paths.verify()


def test_pinned_walk_honors_deadline(snapshot_paths, monkeypatch):
    """Cached reads cannot extend the caller's deadline."""
    paths, parent, _ = snapshot_paths
    os.close(paths.open(parent / "first"))
    monkeypatch.setattr(capture.time, "monotonic", lambda: float("inf"))
    with pytest.raises(capture.SnapshotError, match="timed out"):
        os.close(paths.open(parent / "second"))


def test_pinned_directory_metadata_is_bounded(snapshot_paths, monkeypatch):
    """Eviction bounds descriptors; a separate ceiling bounds remembered paths."""
    paths, parent, _ = snapshot_paths
    monkeypatch.setattr(capture, "MAX_CAPTURE_DIRECTORIES", 1)
    with pytest.raises(capture.SnapshotError, match="directory limit"):
        os.close(paths.open(parent / "first"))


def test_close_releases_all_pinned_descriptors(snapshot_paths):
    """Failure/Stop cleanup closes every cached descriptor and is idempotent."""
    paths, parent, _ = snapshot_paths
    os.close(paths.open(parent / "first"))
    descriptors = list(paths._fds.values())
    paths.close()
    paths.close()
    assert not paths._fds
    for fd in descriptors:
        with pytest.raises(OSError) as error:
            os.fstat(fd)
        assert error.value.errno == errno.EBADF


def test_capture_rechecks_parent_after_last_byte_read(
    tmp_path, project_snapshot_inputs, monkeypatch
):
    """A replaced artifact parent invalidates a capture before it is returned."""
    root, toolchain, source, artifact, setup = project_snapshot_inputs
    parent = root / "dependencies"
    parent.mkdir()
    artifact = artifact.rename(parent / artifact.name)
    setup["importArts"] = {"Dependency": [[str(artifact)]]}
    original = capture._store_file

    def replace_parent(path, *args, **kwargs):
        result = original(path, *args, **kwargs)
        if path == artifact:
            parent.rename(root / "old-dependencies")
            parent.mkdir()
        return result

    monkeypatch.setattr(capture, "_store_file", replace_parent)
    with pytest.raises(capture.SnapshotError, match="directory"):
        capture.capture(
            tmp_path / "snapshot", source, setup, toolchain, root, threading.Event()
        )


def test_pinned_reads_hash_new_file_bytes(snapshot_paths, monkeypatch):
    """Only parent handles are cached; replacing a regular leaf rereads bytes."""
    paths, parent, _ = snapshot_paths
    first = capture._hash_file(parent / "first", max_bytes=100, paths=paths)
    replacement = parent / "replacement"
    replacement.write_bytes(b"new bytes")
    replacement.replace(parent / "first")
    second = capture._hash_file(parent / "first", max_bytes=100, paths=paths)
    paths.verify()
    assert first != second


@pytest.mark.parametrize("kind", ["artifact", "configuration", "toolchain"])
def test_capture_root_guards_resolve_links_on_every_input(
    project_snapshot_inputs, tmp_path, kind
):
    """Cheaper lexical checks still reject all three physical root-escape paths."""
    root, toolchain, source, artifact, setup = project_snapshot_inputs
    outside = tmp_path / "outside"
    outside.write_bytes(b"outside")
    configuration = None
    if kind == "artifact":
        artifact.unlink()
        artifact.symlink_to(outside)
    elif kind == "configuration":
        (root / "config.toml").symlink_to(outside)
        configuration = {"config.toml": "0" * 64}
    else:
        (toolchain / "lib/lean/Escape.olean").symlink_to(outside)
    with pytest.raises(capture.SnapshotError, match="escaped|outside"):
        capture.capture(
            tmp_path / "snapshot",
            source,
            setup,
            toolchain,
            root,
            threading.Event(),
            configuration=configuration,
        )
