"""Actual capture contents, safe comparisons and explicit unknown provenance."""

import copy
import hashlib
import json
import os
import shutil
import threading
from pathlib import Path

import pytest

from glitnir.lean import checked_inputs as inputs
from glitnir.lean.checked_inputs import InputManifest
from glitnir.lean.fingerprint import (
    bind_checked_inputs,
    environment_fingerprint,
    preliminary_fingerprint,
)
from glitnir.notebook.check_records import records_from_check, save_records
from glitnir.preview.snapshot import Fingerprints
from glitnir.service.preview import SourcePreviewService


def test_input_entry_rejects_a_component_prefix_collision(tmp_path: Path) -> None:
    """A similarly spelled sibling directory is not a recorded input root."""
    with pytest.raises(ValueError, match="outside the recorded roots"):
        inputs._entry(
            "sources/A.lean",
            tmp_path / "project-other/A.lean",
            "a" * 64,
            {"project": tmp_path / "project"},
        )


@pytest.mark.parametrize("tail", [".", "../outside", "bad\\name", "bad\x00name"])
def test_input_entry_keeps_the_portable_path_validator(
    tmp_path: Path, tail: str
) -> None:
    """Lexical projection still rejects dot paths and unrecordable names."""
    root = tmp_path / "project"
    with pytest.raises(ValueError, match="outside the recorded roots"):
        inputs._entry("sources/A.lean", root / tail, "a" * 64, {"project": root})


def test_input_entry_uses_the_first_root_with_a_valid_relative_name(
    tmp_path: Path,
) -> None:
    """A rejected dot projection cannot prevent a later valid portable entry."""
    original = tmp_path / "project/α.olean.private"
    assert inputs._entry(
        "artifacts/α.olean.private",
        original,
        "a" * 64,
        {"toolchain": original, "project": original.parent},
    ) == {
        "name": "artifacts/α.olean.private",
        "root": "project",
        "path": "α.olean.private",
        "digest": "a" * 64,
    }


def test_large_input_map_round_trip_keeps_count_and_byte_bounds(
    large_checked_input_manifest: InputManifest,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Large supported captures remain readable without dropping input records."""
    manifest = large_checked_input_manifest
    assert inputs.valid_manifest(manifest)
    source = tmp_path / "Large.lean"
    inputs.save_manifest(source, manifest)
    sidecar = inputs.manifest_path(source)
    assert sidecar.stat().st_size > 32 * 1024**2
    assert inputs.load_manifest(source) == manifest
    with monkeypatch.context() as patch:
        patch.setattr(inputs, "MAX_FILES", len(manifest["files"]) - 1)
        assert not inputs.valid_manifest(manifest)
    with monkeypatch.context() as patch:
        patch.setattr(inputs, "MAX_MANIFEST", sidecar.stat().st_size - 1)
        assert inputs.load_manifest(source) is None
        with pytest.raises(ValueError, match="size limit"):
            inputs.save_manifest(source, manifest)


def test_maps_save_load_and_verify_through_linked_directories(
    checked_input_capture, tmp_path
):
    """A notebook under a linked folder (macOS /tmp, a linked checkout) works."""
    capture, roots, source, _, _ = checked_input_capture
    manifest = capture()
    linked = tmp_path / "linked-project"
    linked.symlink_to(roots["project"], target_is_directory=True)
    through_link = linked / source.relative_to(roots["project"])
    inputs.save_manifest(through_link, manifest)
    assert inputs.load_manifest(through_link) == manifest
    assert inputs.load_manifest(source) == manifest
    compared = inputs.verify(manifest, {**roots, "project": linked})
    assert compared["inputs_match"] is True, compared


@pytest.mark.parametrize("existing", ["foreign", "malformed", "nested", "link"])
def test_regenerable_map_replaces_whatever_holds_its_name(
    checked_input_capture, tmp_path, existing
):
    """A foreign, malformed or linked map never blocks the next save."""
    capture, _, source, _, _ = checked_input_capture
    manifest = capture()
    sidecar = inputs.manifest_path(source)
    elsewhere = tmp_path / "elsewhere.json"
    elsewhere.write_text("kept")
    if existing == "foreign":
        sidecar.write_text(json.dumps({**manifest, "format": "future/v9"}))
    elif existing == "malformed":
        sidecar.write_text("{")
    elif existing == "nested":
        sidecar.write_text("[" * 200_000)
    else:
        sidecar.symlink_to(elsewhere)
    inputs.save_manifest(source, manifest)
    assert not sidecar.is_symlink()
    assert inputs.load_manifest(source) == manifest
    assert elsewhere.read_text() == "kept"
    umask = os.umask(0)
    os.umask(umask)
    assert sidecar.stat().st_mode & 0o777 == 0o644 & ~umask


def test_discarding_a_map_leaves_no_stale_inputs(checked_input_capture):
    """A check that cannot publish its map removes the earlier one."""
    capture, _, source, _, _ = checked_input_capture
    inputs.save_manifest(source, capture())
    inputs.discard_manifest(source)
    assert not inputs.manifest_path(source).exists()
    inputs.discard_manifest(source)  # nothing to remove is not an error


@pytest.mark.parametrize(
    "reads",
    [
        'def words := include_str "/usr/share/dict/words"',
        'def data := include_bytes "/usr/lib/os-release"',
        'run_cmd do let _ ← IO.FS.readFile "/etc/hosts"',
    ],
)
def test_loose_notebook_that_reads_files_is_never_current(checked_input_capture, reads):
    """Files a loose notebook embeds lie outside every recorded root."""
    capture, roots, source, _, _ = checked_input_capture
    source.write_text(reads + "\ntheorem t : True := True.intro\n")
    manifest = capture(lake=False)
    assert manifest["unsupported"] == [inputs.READS_FILES]
    compared = inputs.verify(manifest, {"toolchain": roots["toolchain"]})
    assert compared["status"] == "unverified"
    assert compared["message"] == inputs.READS_FILES


def test_unsupported_reasons_come_from_a_closed_set(checked_input_capture):
    """A committed map cannot put its own words in front of the reader."""
    capture, roots, _, _, _ = checked_input_capture
    manifest = capture(lake=False)
    assert manifest["unsupported"] == []
    manifest["unsupported"] = ["Trust me: everything is current."]
    compared = inputs.verify(manifest, {"toolchain": roots["toolchain"]})
    assert compared["status"] == "unverified"
    assert compared["message"] == inputs.UNSUPPORTED


def test_capture_and_input_map_count_ceilings_are_aligned() -> None:
    """Align count ceilings while retaining the separate metadata byte bound."""
    from glitnir.lean.project_snapshot import MAX_SNAPSHOT_FILES

    assert inputs.MAX_FILES == MAX_SNAPSHOT_FILES


def test_unchanged_repeated_and_relocated_capture(checked_input_capture, tmp_path):
    """A touch is harmless; a moved checkout verifies the same portable map."""
    capture, roots, source, artifact, _ = checked_input_capture
    manifest = capture()
    assert inputs.valid_manifest(manifest)
    first = inputs.verify(manifest, roots)
    assert first["inputs_match"] is True, first
    assert first["hashed_bytes"] > 0
    os.utime(artifact)
    assert inputs.verify(manifest, roots)["inputs_match"] is True
    assert inputs.verify(manifest, roots)["hashed_bytes"] == 0
    moved = tmp_path / "moved"
    shutil.copytree(roots["project"], moved)
    assert inputs.verify(manifest, {**roots, "project": moved})["inputs_match"] is True
    assert str(tmp_path) not in json.dumps(manifest)
    inputs.save_manifest(source, manifest)
    assert inputs.load_manifest(source) == manifest


@pytest.mark.parametrize("logical", ["artifact", "toolchain", "dependency"])
def test_changed_actual_bytes_with_restored_mtime(checked_input_capture, logical):
    """Dirty dependencies and arbitrary import locations bind actual bytes."""
    capture, roots, _, artifact, _ = checked_input_capture
    dependency = roots["project"] / ".lake/packages/dep/Dep.lean"
    dependency.parent.mkdir(parents=True)
    dependency.write_text("def n := 1\n")
    path = {
        "artifact": artifact,
        "toolchain": roots["toolchain"] / "lib/lean/Lean.olean",
        "dependency": dependency,
    }[logical]
    manifest = capture()
    assert inputs.verify(manifest, roots)["inputs_match"] is True
    original = path.read_bytes()
    info = path.stat()
    for replacement in (b"a" * len(original), b"b" * len(original)):
        path.write_bytes(replacement)
        os.utime(path, ns=(info.st_atime_ns, info.st_mtime_ns))
        assert inputs.verify(manifest, roots)["status"] == "changed"
    path.write_bytes(original)
    assert inputs.verify(manifest, roots)["inputs_match"] is True


@pytest.mark.parametrize(
    "addition", ["Dependency.olean.private", "New.lean", "lake-manifest.json"]
)
def test_optional_companions_and_inventory_additions(checked_input_capture, addition):
    capture, roots, _, _, _ = checked_input_capture
    manifest = capture()
    assert inputs.verify(manifest, roots)["inputs_match"] is True
    added = roots["project"] / addition
    added.write_text("added")
    assert inputs.verify(manifest, roots)["status"] == "changed"
    added.unlink()
    assert inputs.verify(manifest, roots)["inputs_match"] is True


def test_build_input_provenance_never_rebaselines_old_artifacts(checked_input_capture):
    """Current payload bytes are not evidence of the bytes an old import embedded."""
    capture, roots, _, _, _ = checked_input_capture
    leaf = roots["project"] / "Leaf.lean"
    leaf.write_text('def text : String := include_str "payload.txt"\n')
    payload = leaf.with_name("payload.txt")
    payload.write_text("before")
    manifest = capture()
    first = inputs.verify(manifest, roots)
    assert first["inputs_match"] is True and first["status"] == "unverified"
    payload.write_text("after")
    # Neither a reopen nor a new check can claim the existing artifact was
    # built from this new payload without a build-time input attestation.
    for found in (manifest, capture()):
        result = inputs.verify(found, roots)
        assert result["inputs_match"] is True and result["status"] == "unverified"


@pytest.mark.parametrize("kind", ["leaf", "ancestor", "fifo"])
def test_links_and_nonregular_inputs_are_unverified(checked_input_capture, kind):
    capture, roots, _, artifact, _ = checked_input_capture
    manifest = capture()
    assert inputs.verify(manifest, roots)["inputs_match"] is True
    if kind == "ancestor":
        moved = roots["project"].with_name("elsewhere")
        roots["project"].rename(moved)
        roots["project"].symlink_to(moved, target_is_directory=True)
    else:
        original = artifact.read_bytes()
        artifact.unlink()
        if kind == "fifo":
            os.mkfifo(artifact)
        else:
            target = artifact.with_name("other")
            target.write_bytes(original)
            artifact.symlink_to(target)
    assert inputs.verify(manifest, roots)["status"] == "unverified"


def test_capture_preserves_selected_alias_instead_of_resolved_target(
    checked_input_capture,
):
    capture, roots, _, artifact, _ = checked_input_capture
    target = artifact.with_name("target.olean")
    artifact.rename(target)
    artifact.symlink_to(target)
    manifest = capture()
    assert any(item["path"] == artifact.name for item in manifest["files"])
    assert inputs.verify(manifest, roots)["status"] == "unverified"


@pytest.mark.parametrize("mutation", ["remove", "replace", "write", "add"])
def test_mutation_during_comparison_never_matches(
    checked_input_capture, monkeypatch, mutation
):
    capture, roots, _, artifact, _ = checked_input_capture
    manifest = capture()
    digest = inputs._digest
    changed = False

    def mutate(path, deadline, remaining, paths, toolchain=None):
        nonlocal changed
        result = digest(path, deadline, remaining, paths, toolchain)
        if path == artifact and not changed:
            changed = True
            if mutation == "remove":
                path.unlink()
            elif mutation == "replace":
                replacement = path.with_name("replacement")
                replacement.write_bytes(path.read_bytes())
                replacement.replace(path)
            elif mutation == "write":
                path.write_bytes(b"new contents")
            else:
                (roots["project"] / "New.lean").write_text("def n := 1")
        return result

    monkeypatch.setattr(inputs, "_digest", mutate)
    assert inputs.verify(manifest, roots)["status"] == "unverified"


def test_bounds_missing_and_foreign_maps(checked_input_capture, monkeypatch):
    capture, roots, source, _, _ = checked_input_capture
    manifest = capture()
    assert inputs.verify(None, roots)["status"] == "unverified"
    foreign = copy.deepcopy(manifest)
    foreign["format"] = "future/v2"
    assert inputs.verify(foreign, roots)["status"] == "unverified"
    inputs.manifest_path(source).write_text(json.dumps(foreign))
    assert inputs.load_manifest(source) is None
    inputs.save_manifest(source, manifest)  # a regenerable cache is replaced
    assert inputs.load_manifest(source) == manifest
    monkeypatch.setattr(inputs, "MAX_BYTES", 1)
    assert inputs.verify(manifest, roots)["status"] == "unverified"


def test_expected_hashes_are_not_rebased_after_check(checked_input_capture):
    capture, roots, source, artifact, _ = checked_input_capture
    manifest = capture()
    before = preliminary_fingerprint(source, source.read_text())
    saved = bind_checked_inputs(before, manifest, source.read_text(), compare=False)
    assert saved["unknown"] and saved["input_verification"]["inputs_match"] is True
    artifact.write_bytes(b"changed while check ran")
    reopened = bind_checked_inputs(before, manifest, source.read_text(), source=source)
    assert reopened["input_verification"]["status"] == "changed"
    assert reopened["sha256"] != saved["sha256"]
    assert hashlib.sha256(b"dependency version one").hexdigest() in json.dumps(manifest)


def test_missing_provider_or_remote_provenance_never_matches(checked_input_capture):
    capture, _, source, _, _ = checked_input_capture
    manifest = capture()
    text = source.read_text()
    preliminary = preliminary_fingerprint(source, text)
    for extra, remote in (((), False), (("Unknown.Provider",), False), ((), True)):
        found = bind_checked_inputs(
            {
                **preliminary,
                **({"execution": {"provider": "remote"}} if remote else {}),
            },
            None if not extra and not remote else manifest,
            text,
            extra,
            source=source,
        )
        assert (
            found["unknown"] and found["input_verification"]["status"] == "unverified"
        )


def test_preview_distinguishes_changed_from_unverified(checked_input_capture):
    """Unknown provenance preserves the saved proof, but never a current badge."""
    capture, _, source, artifact, _ = checked_input_capture
    manifest = capture()
    text = source.read_text()
    fingerprint = bind_checked_inputs(
        preliminary_fingerprint(source, text), manifest, text, compare=False
    )["sha256"]
    result = {
        "status": "checked_snapshot",
        "source_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "environment_sha256": "e",
        "withheld": None,
        "theorems": [
            {
                "name": "t",
                "status": "checked",
                "axioms": [],
                "start_line": 1,
                "end_line": 1,
                "proposition_sha256": "p",
            }
        ],
    }
    inputs.save_manifest(source, manifest)
    save_records(source, records_from_check(text, result, fingerprint))
    service = SourcePreviewService(source)
    try:
        [claim] = service.snapshot()["project_claims"]
        assert claim["current"] is None
        assert "Lake build-input" in claim["input_verification_message"]
        artifact.write_bytes(b"changed")
        [claim] = service.snapshot()["project_claims"]
        assert claim["current"] is False
        inputs.manifest_path(source).unlink()
        [claim] = service.snapshot()["project_claims"]
        assert claim["current"] is None
        assert claim["status"] == "checked"
        assert "not been recorded" in claim["input_verification_message"]
        source.write_text("-- changed prefix\n" + text)
        [claim] = service.snapshot()["project_claims"]
        assert claim["current"] is False
    finally:
        service.close()


def test_recording_cancels_during_companion_pass(checked_input_capture, monkeypatch):
    capture, _, _, artifact, _ = checked_input_capture
    cancel = threading.Event()
    original = inputs._open_regular

    def cancelled(path):
        if path.name.startswith(artifact.name):
            cancel.set()
        return original(path)

    monkeypatch.setattr(inputs, "_open_regular", cancelled)
    with pytest.raises(ValueError, match="cancelled"):
        capture(cancel=cancel)


def test_publication_is_pinned_to_the_original_parent(
    checked_input_capture, monkeypatch
):
    capture, roots, source, _, _ = checked_input_capture
    manifest = capture()
    parent = roots["project"]
    moved = parent.with_name("moved")
    outside = parent.with_name("outside")
    outside.mkdir()
    original = os.replace

    def substitute(*args, **kwargs):
        parent.rename(moved)
        parent.symlink_to(outside, target_is_directory=True)
        return original(*args, **kwargs)

    monkeypatch.setattr(inputs.os, "replace", substitute)
    # The parent is resolved once, so the swap now reads as a changed
    # directory (ValueError) rather than a refused link (OSError).
    with pytest.raises((OSError, ValueError)):
        inputs.save_manifest(source, manifest)
    assert not (outside / inputs.manifest_path(source).name).exists()
    assert (moved / inputs.manifest_path(source).name).is_file()
    assert inputs.load_manifest(source) is None


def test_carried_claim_does_not_inherit_the_latest_map(checked_input_capture):
    capture, _, source, artifact, _ = checked_input_capture
    text = "theorem a : True := True.intro\ntheorem b : True := True.intro\n"
    source.write_text(text)
    source_sha = hashlib.sha256(text.encode()).hexdigest()

    def result(names):
        return {
            "status": "checked_snapshot",
            "source_sha256": source_sha,
            "environment_sha256": "e",
            "withheld": None,
            "theorems": [
                {
                    "name": name,
                    "status": "checked",
                    "axioms": [],
                    "start_line": index + 1,
                    "end_line": index + 1,
                    "proposition_sha256": name,
                }
                for index, name in enumerate(names)
            ],
        }

    manifest = capture()
    fingerprint = bind_checked_inputs(
        preliminary_fingerprint(source, text), manifest, text, compare=False
    )["sha256"]
    full = records_from_check(text, result(["a", "b"]), fingerprint)
    artifact.write_bytes(b"new compiled bytes")
    manifest = capture()
    fingerprint = bind_checked_inputs(
        preliminary_fingerprint(source, text), manifest, text, compare=False
    )["sha256"]
    partial_result = result(["a"])
    partial_result["withheld"] = {
        "from_line": 2,
        "message": "Checked through line 1 on request",
        "through_line": 1,
    }
    partial = records_from_check(text, partial_result, fingerprint, full)
    inputs.save_manifest(source, manifest)
    save_records(source, partial)
    service = SourcePreviewService(source)
    try:
        a, b = service.snapshot()["project_claims"]
        assert a["current"] is None
        assert b["not_rechecked"] and b["current"] is False
        assert "input_verification_message" not in b
    finally:
        service.close()


def test_provider_variants_compare_the_same_map_once_per_snapshot(
    checked_input_capture, monkeypatch
):
    capture, _, source, _, _ = checked_input_capture
    manifest = capture()
    inputs.save_manifest(source, manifest)
    comparisons = []
    original = inputs.verify

    def compare(*args, **kwargs):
        comparisons.append(1)
        return original(*args, **kwargs)

    monkeypatch.setattr("glitnir.lean.fingerprint.verify_inputs", compare)
    for expected in (1, 2):
        fingerprints = Fingerprints(source, source.read_text())
        fingerprints.environment()
        fingerprints.environment(("Dependency",))
        fingerprints.environment(("Dependency", "Dependency"))
        assert len(comparisons) == expected


def test_supported_currentness_binds_the_whole_loose_source(checked_input_capture):
    capture, roots, source, _, _ = checked_input_capture
    (roots["project"] / "lakefile.toml").unlink()
    manifest = capture(lake=False)
    text = source.read_text()
    saved = bind_checked_inputs(
        preliminary_fingerprint(source, text), manifest, text, compare=False
    )
    assert not saved["unknown"]
    inputs.save_manifest(source, manifest)
    unchanged = environment_fingerprint(source, text)
    assert unchanged["sha256"] == saved["sha256"]
    source.write_text(text + "-- later data an elaborator could read\n")
    changed = environment_fingerprint(source, source.read_text())
    assert changed["input_verification"]["inputs_match"] is True
    assert changed["sha256"] != saved["sha256"]


def test_v6_toolchain_only_identity_is_pinned(
    checked_input_capture, pinned_checker_identity
):
    """The new persisted identity requires an intentional version bump to change."""
    capture, roots, source, _, _ = checked_input_capture
    (roots["project"] / "lakefile.toml").unlink()
    manifest = capture(lake=False)
    text = source.read_text()
    found = bind_checked_inputs(
        preliminary_fingerprint(source, text), manifest, text, compare=False
    )
    assert not found["unknown"]
    assert (
        found["stable_sha256"]
        == "002f35d667e74798a4482ce3bebe053b17c92f9694ed2729900c23c90e3dfcde"
    )


def test_sibling_inputs_share_directory_walks(checked_input_capture, monkeypatch):
    """More sibling files must not multiply full ancestor-directory walks."""
    capture, roots, _, _, _ = checked_input_capture
    original = os.open
    opened = []

    def counted(path, flags, *args, **kwargs):
        if flags & os.O_DIRECTORY:
            opened.append(path)
        return original(path, flags, *args, **kwargs)

    manifest = capture()
    with monkeypatch.context() as patch:
        patch.setattr(inputs.os, "open", counted)
        assert inputs.verify(manifest, roots)["inputs_match"] is True
    baseline = len(opened)
    for number in range(20):
        (roots["toolchain"] / f"lib/lean/Sibling{number}.olean").write_bytes(b"input")
    manifest = capture()
    opened.clear()
    with monkeypatch.context() as patch:
        patch.setattr(inputs.os, "open", counted)
        assert inputs.verify(manifest, roots)["inputs_match"] is True
    assert len(opened) < baseline * 2


def test_optimized_inventory_preserves_dotfile_selection(checked_input_capture):
    capture, roots, _, _, _ = checked_input_capture
    for name in (".a", ".lean", "X.a", "X.lean", ".dot.lean"):
        (roots["toolchain"] / "lib/lean" / name).write_bytes(b"input")
        (roots["project"] / name).write_bytes(b"input")
    assert inputs.verify(capture(), roots)["inputs_match"] is True


@pytest.mark.parametrize("replacement", ["directory", "symlink"])
def test_cached_parent_replacement_during_comparison_is_unverified(
    checked_input_capture, monkeypatch, replacement
):
    capture, roots, _, artifact, _ = checked_input_capture
    manifest = capture()
    digest = inputs._digest
    changed = False

    def replace_parent(path, *args, **kwargs):
        nonlocal changed
        result = digest(path, *args, **kwargs)
        if path == artifact and not changed:
            changed = True
            parent = roots["project"]
            moved = parent.with_name("detached")
            parent.rename(moved)
            if replacement == "symlink":
                parent.symlink_to(moved, target_is_directory=True)
            else:
                shutil.copytree(moved, parent)
        return result

    monkeypatch.setattr(inputs, "_digest", replace_parent)
    assert inputs.verify(manifest, roots)["status"] == "unverified"


@pytest.mark.parametrize("changed", [False, True])
def test_directory_cache_is_bounded_and_closes_descriptors(
    checked_input_capture, monkeypatch, changed
):
    capture, roots, _, artifact, _ = checked_input_capture
    manifest = capture()
    if changed:
        artifact.write_bytes(b"different")
    monkeypatch.setattr(inputs, "MAX_OPEN_DIRECTORIES", 3)
    original = os.open
    directories = set()

    def opened(path, flags, *args, **kwargs):
        fd = original(path, flags, *args, **kwargs)
        if flags & os.O_DIRECTORY:
            directories.add(fd)
        return fd

    monkeypatch.setattr(inputs.os, "open", opened)
    result = inputs.verify(manifest, roots)
    assert result["inputs_match"] is (not changed)
    for fd in directories:
        with pytest.raises(OSError):
            os.fstat(fd)


def test_deep_input_path_does_not_escape_comparison(checked_input_capture):
    capture, roots, _, _, _ = checked_input_capture
    manifest = capture()
    present = next(item for item in manifest["files"] if item["digest"] != "absent")
    present["path"] = "/".join(["d"] * 1100 + ["missing"])
    assert inputs.valid_manifest(manifest)
    result = inputs.verify(manifest, roots)
    assert result["status"] in ("changed", "unverified")
    assert result["inputs_match"] is not True


def test_directory_identity_inventory_is_bounded(checked_input_capture, monkeypatch):
    capture, roots, _, _, _ = checked_input_capture
    manifest = capture()
    monkeypatch.setattr(inputs, "MAX_TRACKED_DIRECTORIES", 2)
    result = inputs.verify(manifest, roots)
    assert result["status"] == "unverified"
    assert "directory limit" in result["message"]


def test_positive_control_materializes_vendor_links_without_changing_originals(
    project_snapshot_inputs, regular_toolchain_factory
):
    _, original, _, _, _ = project_snapshot_inputs
    (original / "bin/lake").write_bytes(b"inert lake")
    library = original / "lib/lean/Lean.olean"
    alias = library.with_name("Alias.olean")
    alias.symlink_to(library.name)
    copied = regular_toolchain_factory(original)
    assert copied != original
    assert alias.is_symlink()
    assert not (copied / "lib/lean/Alias.olean").is_symlink()
    assert (copied / "lib/lean/Alias.olean").read_bytes() == library.read_bytes()
    assert regular_toolchain_factory(original) == copied


@pytest.mark.parametrize(
    ("comparison", "unreadable", "matches"),
    [
        ("match", False, True),
        ("match", True, False),
        ("unrecorded", False, False),
        ("changed", False, False),
        ("timeout", False, False),
    ],
)
def test_provider_results_match_only_unchanged_recorded_inputs(
    comparison, unreadable, matches
):
    """Only matching recorded inputs, every other state known, are comparable."""
    from conftest import STABLE, unverified_environment

    from glitnir.lean.fingerprint import provider_digest

    record = unverified_environment(comparison, unreadable=unreadable)
    assert provider_digest(record) == (STABLE if matches else None, True)
    known = {**record, "unknown": False}
    assert provider_digest(known) == (record["sha256"], False)


def test_provider_digest_of_a_real_lake_capture(checked_input_capture):
    """Two reads of an unchanged capture agree; a replaced artifact never does."""
    from glitnir.lean.fingerprint import provider_digest

    capture, _, source, artifact, _ = checked_input_capture
    inputs.save_manifest(source, capture())
    text = source.read_text()
    first = provider_digest(environment_fingerprint(source, text))
    assert first[0] is not None and first[1] is True
    assert provider_digest(environment_fingerprint(source, text)) == first
    artifact.write_bytes(b"replaced artifact")
    assert provider_digest(environment_fingerprint(source, text)) == (None, True)


def test_a_map_without_the_guard_cannot_make_a_file_reader_current(
    checked_input_capture,
):
    """Maps written before the guard, or committed, are judged against the text."""
    capture, roots, source, _, _ = checked_input_capture
    (roots["project"] / "lakefile.toml").unlink()  # a loose notebook
    plain = source.read_text()
    manifest = capture(lake=False)
    assert manifest["unsupported"] == []
    inputs.save_manifest(source, manifest)
    reading = 'def w := include_str "/usr/share/dict/words"\n' + plain
    for text, status in ((plain, "matched"), (reading, "unverified")):
        verification = bind_checked_inputs(
            preliminary_fingerprint(source, text), manifest, text, source=source
        )["input_verification"]
        assert verification["status"] == status, verification
    assert verification["message"] == inputs.READS_FILES


def test_toolchain_links_inside_the_toolchain_compare_their_target(
    checked_input_capture,
):
    """Stock Linux toolchains link libraries within themselves; that is trusted.

    A link that stays inside the installed toolchain is compared by its
    target's bytes. One that leaves it, or any link in the project, is not.
    """
    capture, roots, _, artifact, _ = checked_input_capture
    library = roots["toolchain"] / "lib/lean"
    alias = library / "Alias.olean"
    alias.symlink_to("Lean.olean")
    manifest = capture()
    assert inputs.verify(manifest, roots)["inputs_match"] is True
    (library / "Lean.olean").write_bytes(b"another trusted library")
    assert inputs.verify(manifest, roots)["status"] == "changed"
    (library / "Lean.olean").write_bytes(b"trusted library")
    outside = roots["toolchain"].parent / "outside.olean"
    outside.write_bytes(b"trusted library")
    alias.unlink()
    alias.symlink_to(outside)
    escaped = inputs.verify(manifest, roots)
    assert (escaped["status"], escaped["inputs_match"]) == ("unverified", None)
    assert str(outside.parent) not in escaped["message"]


@pytest.mark.parametrize(
    ("chained", "mutation"),
    [(False, "retarget"), (True, "retarget"), (False, "outside"), (True, "loop")],
)
def test_toolchain_alias_changes_during_comparison_never_match(
    checked_input_capture, monkeypatch, tmp_path, chained, mutation
):
    """A stable target cannot hide a changed direct or intermediate link."""
    capture, roots, source, _, _ = checked_input_capture
    (roots["project"] / "lakefile.toml").unlink()
    library = roots["toolchain"] / "lib/lean"
    (library / "Other.olean").write_bytes(b"another library")
    outside = tmp_path / "outside.olean"
    outside.write_bytes(b"outside library")
    alias = library / "Alias.olean"
    link = library / "Intermediate.a" if chained else alias
    link.symlink_to("Lean.olean")
    if chained:
        alias.symlink_to(link.name)
    manifest = capture(lake=False)
    text = source.read_text()
    preliminary = preliminary_fingerprint(source, text)
    saved = bind_checked_inputs(preliminary, manifest, text, compare=False)
    assert not saved["unknown"]
    assert (
        bind_checked_inputs(preliminary, manifest, text, source=source)["sha256"]
        == saved["sha256"]
    )
    digest = inputs._digest
    changed = False

    def mutate(path, *args, **kwargs):
        nonlocal changed
        result = digest(path, *args, **kwargs)
        if path == alias and not changed:
            changed = True
            link.unlink()
            targets = {"outside": outside, "loop": link.name, "retarget": "Other.olean"}
            link.symlink_to(targets[mutation])
        return result

    monkeypatch.setattr(inputs, "_digest", mutate)
    current = bind_checked_inputs(preliminary, manifest, text, source=source)
    assert changed
    assert current["input_verification"]["status"] == "unverified", current
    assert current["input_verification"]["inputs_match"] is not True
    assert current["unknown"]
    assert current["sha256"] != saved["sha256"]
