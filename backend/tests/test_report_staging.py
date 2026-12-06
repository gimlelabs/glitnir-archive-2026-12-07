"""Sparse reference namespaces preserve isolation and candidate provenance."""

import os
from pathlib import Path

import pytest

from glitnir.lean import project_checking, scratch
from glitnir.lean.project_snapshot import SnapshotError


@pytest.mark.parametrize(
    "report_staging", ["Own", "Foo", "Foo.Bar", "Foo.Bar.Deep"], indirect=True
)
def test_reference_aliases_only_unshared_ancestor_subtrees(report_staging):
    """Imports beneath an own namespace and sibling companions stay visible."""
    frozen, environment = report_staging
    reference = project_checking._report_root(frozen, environment, "reference")
    candidate = project_checking._report_root(frozen, environment, "candidate")
    assert (reference / "Library").is_symlink()
    assert not (candidate / "Library").is_symlink()
    for key, root in (("reference", reference), ("candidate", candidate)):
        own = root / Path(*environment.module.split("."))
        for suffix in (".olean", ".olean.server", ".olean.private"):
            path = Path(str(own) + suffix)
            assert not path.is_symlink()
            assert path.read_bytes() == key.encode() + suffix.encode()
        for name in frozen.snapshot.digests:
            relative = name.removeprefix("artifacts/")
            assert (root / relative).read_bytes() == (
                frozen.snapshot.artifacts / relative
            ).read_bytes()
            if key == "candidate":
                assert os.readlink(root / relative) == str(
                    frozen.snapshot.artifacts / relative
                )


def test_reference_ignores_empty_dependency_namespaces(report_staging):
    """An empty directory must not shadow a package in Lean's next root."""
    frozen, environment = report_staging
    (frozen.snapshot.artifacts / "Empty/Subdir").mkdir(parents=True)
    root = project_checking._report_root(frozen, environment, "reference")
    assert not (root / "Empty").exists()


@pytest.mark.parametrize("linked", ["Library/Foreign", "Library/Cycle"])
def test_reference_refuses_unrecorded_directory_links(report_staging, tmp_path, linked):
    """Aliasing a subtree never exposes a foreign or cyclic directory link."""
    frozen, environment = report_staging
    target = tmp_path if linked.endswith("Foreign") else frozen.snapshot.artifacts
    (frozen.snapshot.artifacts / linked).symlink_to(target, target_is_directory=True)
    with pytest.raises(SnapshotError):
        project_checking._report_root(frozen, environment, "reference")


def test_reference_cleanup_never_changes_alias_targets(report_staging):
    """Scratch removal unlinks directory aliases without chmodding frozen data."""
    frozen, environment = report_staging
    before = {
        name: (frozen.snapshot.artifacts / name.removeprefix("artifacts/")).read_bytes()
        for name in frozen.snapshot.digests
    }
    root = project_checking._report_root(frozen, environment, "reference")
    scratch._remove(root)
    assert not root.exists()
    assert all(
        (frozen.snapshot.artifacts / name.removeprefix("artifacts/")).read_bytes()
        == content
        for name, content in before.items()
    )


@pytest.mark.parametrize("report_staging", ["Foo.Bar", "K.Bar"], indirect=True)
def test_reference_rejects_filesystem_name_collisions(report_staging):
    """Case/normalization aliases cannot turn an own parent into a dependency link."""
    frozen, environment = report_staging
    own = environment.module.split(".")[0]
    spelling = "foo" if own == "Foo" else "\u212a"
    original = frozen.snapshot.artifacts / "Foo"
    original.rename(frozen.snapshot.artifacts / spelling)
    digests = {
        name.replace("artifacts/Foo/", f"artifacts/{spelling}/"): digest
        for name, digest in frozen.snapshot.digests.items()
    }
    frozen.snapshot.digests.clear()
    frozen.snapshot.digests.update(digests)
    if not (frozen.snapshot.artifacts / own).exists():
        pytest.skip("Filesystem distinguishes these names")
    before = (frozen.snapshot.artifacts / spelling / "Other.olean").read_bytes()
    with pytest.raises((SnapshotError, OSError)):
        project_checking._report_root(frozen, environment, "reference")
    assert (frozen.snapshot.artifacts / spelling / "Other.olean").read_bytes() == before
    assert not (frozen.snapshot.artifacts / spelling / "Bar.olean").exists()


@pytest.mark.parametrize("suffix", [".olean", ".olean.server", ".olean.private"])
def test_reference_rejects_captured_own_file_conflicts(report_staging, suffix):
    """An artifact cannot substitute for either regular own-module copy."""
    frozen, environment = report_staging
    target = frozen.snapshot.artifacts / (environment.module + suffix)
    target.symlink_to(os.readlink(frozen.snapshot.artifacts / "Library/One.olean"))
    frozen.snapshot.digests["artifacts/" + target.name] = frozen.snapshot.digests[
        "artifacts/Library/One.olean"
    ]
    with pytest.raises(OSError):
        project_checking._report_root(frozen, environment, "reference")
    assert target.is_symlink()


def test_reference_partial_build_cleanup_preserves_frozen_data(
    report_staging, monkeypatch
):
    """An interrupted alias build remains safe for the normal scratch cleanup."""
    frozen, environment = report_staging
    link = Path.symlink_to

    def interrupted(path, target, target_is_directory=False):
        link(path, target, target_is_directory=target_is_directory)
        raise SnapshotError("cancelled during staging")

    monkeypatch.setattr(Path, "symlink_to", interrupted)
    with pytest.raises(SnapshotError, match="cancelled"):
        project_checking._report_root(frozen, environment, "reference")
    scratch._remove(frozen.root)
    for name in frozen.snapshot.digests:
        captured = frozen.snapshot.artifacts / name.removeprefix("artifacts/")
        assert captured.is_symlink()
        assert captured.read_bytes()
        assert captured.stat().st_mode & 0o777 == 0o400


@pytest.mark.parametrize("stop", ["cancel", "deadline", "limit"])
def test_reference_staging_honors_stop_deadline_and_inventory_bound(
    report_staging, monkeypatch, stop
):
    """Stop and capacity failures abort before copying own-module data."""
    from glitnir.lean import report_staging as staging

    frozen, environment = report_staging
    if stop == "cancel":
        frozen.cancel.set()
    elif stop == "deadline":
        frozen.deadline = 0
    else:
        monkeypatch.setattr(staging, "MAX_TRAVERSAL_ENTRIES", 1)
    with pytest.raises(SnapshotError):
        project_checking._report_root(frozen, environment, "reference")
    assert not (frozen.root / "reference-isolated/Own.olean").exists()


@pytest.mark.parametrize("report_staging", ["Foo.Bar"], indirect=True)
def test_reference_staging_honors_stop_during_alias_creation(
    report_staging, monkeypatch
):
    """The real cancellation event interrupts a partially populated namespace."""
    frozen, environment = report_staging
    link = Path.symlink_to

    def stop_after_link(path, target, target_is_directory=False):
        link(path, target, target_is_directory=target_is_directory)
        frozen.cancel.set()

    monkeypatch.setattr(Path, "symlink_to", stop_after_link)
    with pytest.raises(SnapshotError, match="cancelled"):
        project_checking._report_root(frozen, environment, "reference")
    scratch._remove(frozen.root)
    assert (frozen.snapshot.artifacts / "Library/One.olean").read_bytes()


@pytest.mark.parametrize("empty", [False, True])
def test_reference_flat_and_empty_artifact_controls(report_staging, empty):
    """Flat layouts add one alias per file; empty captures add no package roots."""
    import shutil

    frozen, environment = report_staging
    stored = os.readlink(frozen.snapshot.artifacts / "Library/One.olean")
    digest = frozen.snapshot.digests["artifacts/Library/One.olean"]
    shutil.rmtree(frozen.snapshot.artifacts)
    frozen.snapshot.artifacts.mkdir()
    frozen.snapshot.digests.clear()
    if not empty:
        for number in range(5):
            target = frozen.snapshot.artifacts / f"Flat{number}.olean"
            target.symlink_to(stored)
            frozen.snapshot.digests["artifacts/" + target.name] = digest
    root = project_checking._report_root(frozen, environment, "reference")
    assert len(list(root.iterdir())) == (3 if empty else 8)
    assert (root / "Own.olean").read_bytes().startswith(b"reference")


@pytest.mark.parametrize("module", ["Example", "Example.Note", "Example.Deep.Note"])
def test_live_sparse_reference_matches_full_reports(
    prepared_lean_project, monkeypatch, module
):
    """Complete native paired output equals the previous full reference layout."""
    import hashlib
    import json

    root = prepared_lean_project
    source = root / "src" / Path(*module.split("."))
    source = source.with_suffix(".lean")
    source.parent.mkdir(parents=True, exist_ok=True)
    text = "import Example.Helper\ntheorem result : helper = 1 := rfl\n"
    source.write_text(text)
    report_root = project_checking._report_root
    observe = project_checking.run_observer
    state = {}
    comparisons = []

    def remember(frozen, environment, key):
        state["frozen"] = frozen
        return report_root(frozen, environment, key)

    def compare(toolchain, arguments, **options):
        output = observe(toolchain, arguments, **options)
        if "pair" not in arguments:
            return output
        frozen = state["frozen"]
        legacy = frozen.root / "reference-full-isolated"
        legacy.mkdir()
        for dependency in frozen.snapshot.artifacts.rglob("*"):
            if dependency.is_file():
                target = legacy / dependency.relative_to(frozen.snapshot.artifacts)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(dependency)
        project_checking._isolate(frozen.builds["reference"], legacy, module)
        altered = list(arguments)
        index = altered.index("pair") + 2
        sparse = altered[index]
        altered[index] = str(legacy)
        expected = json.loads(
            observe(
                toolchain,
                altered,
                **{**options, "readable": [*options["readable"], legacy]},
            )
        )
        for entry in expected["reference"]["modules"]:
            if entry[1].startswith(str(legacy) + "/"):
                entry[1] = sparse + entry[1][len(str(legacy)) :]
        assert json.loads(output) == expected
        comparisons.append(True)
        return output

    monkeypatch.setattr(project_checking, "_report_root", remember)
    monkeypatch.setattr(project_checking, "run_observer", compare)
    result = project_checking.check_project(
        source, expected_sha256=hashlib.sha256(text.encode()).hexdigest()
    )
    assert result["status"] == "checked_snapshot", result
    assert [theorem["status"] for theorem in result["theorems"]] == ["checked"]
    assert comparisons == [True]


@pytest.mark.parametrize("foreign", ["directory", "cycle", "different_blob"])
def test_reference_rejects_retargeted_recorded_leaves(
    report_staging, tmp_path, foreign
):
    """A recorded filename alone cannot authorize a directory or changed CAS link."""
    frozen, environment = report_staging
    leaf = frozen.snapshot.artifacts / "Library/One.olean"
    leaf.unlink()
    if foreign == "directory":
        target = tmp_path
    elif foreign == "cycle":
        target = frozen.snapshot.artifacts
    else:
        target = Path(os.readlink(frozen.snapshot.artifacts / "Foo/Other.olean"))
    leaf.symlink_to(target)
    with pytest.raises(SnapshotError):
        project_checking._report_root(frozen, environment, "reference")
