"""Lexical relative paths agree with pathlib without changing filesystem policy."""

from pathlib import Path, PurePath, PurePosixPath, PureWindowsPath

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from glitnir.lean import paths
from glitnir.lean.paths import relative_path


def assert_relative_matches(path: PurePath, root: PurePath) -> None:
    """Use pathlib as the oracle for both rejection and exact returned spelling."""
    assert paths.is_relative_path(path, root) is path.is_relative_to(root)
    try:
        expected = path.relative_to(root)
    except ValueError:
        with pytest.raises(ValueError):
            relative_path(path, root)
    else:
        actual = relative_path(path, root)
        assert type(actual) is type(expected)
        assert actual.parts == expected.parts
        assert str(actual) == str(expected)


@pytest.mark.parametrize("flavour", [Path, PurePosixPath, PureWindowsPath])
@pytest.mark.parametrize(
    "path,root",
    [
        (".", "."),
        ("a/b", "."),
        ("/a", "."),
        ("//a", "."),
        ("a", "/"),
        ("/a/b", "/a"),
        ("/ab", "/a"),
        ("/a", "/a"),
        ("../a/b", "../a"),
        ("a/../b", "a"),
        ("a", "a/b"),
        ("/a", "//"),
        ("//a", "/"),
        ("a/β/γ", "a/β"),
        ("a/./b", "a"),
        ("", "."),
        ("/", "/"),
        ("//", "//"),
        ("a\\b", "a"),
        ("a\x00/b", "a\x00"),
    ],
)
def test_relative_path_matches_lexical_boundaries(
    flavour: type[PurePath], path: str, root: str
) -> None:
    """Anchors, empty roots, dot components and prefix collisions stay distinct."""
    assert_relative_matches(flavour(path), flavour(root))


@pytest.mark.parametrize(
    "path,root",
    [
        (r"C:\Root\Leaf", r"c:\root"),
        (r"C:Root\Leaf", r"C:Root"),
        (r"C:Root\Leaf", "."),
        (r"C:\a", r"C:a"),
        (r"C:\a", r"D:\a"),
        (r"\a\b", r"\a"),
        (r"\a\b", "."),
        (r"\\server\share\Leaf", r"\\SERVER\SHARE"),
        (r"\\?\C:\Root\Leaf", r"\\?\c:\ROOT"),
        (r"C:\Straße\Leaf", r"c:\STRASSE"),
    ],
)
def test_relative_path_preserves_windows_flavour(path: str, root: str) -> None:
    """Pure Windows drive, UNC and case rules are testable on every host."""
    assert_relative_matches(PureWindowsPath(path), PureWindowsPath(root))


@pytest.mark.parametrize("name", ["C:", "a:bar", "b:C"])
@pytest.mark.parametrize("anchor", [".", "a", "C:/foo", "//server/share/foo"])
def test_relative_path_keeps_drive_like_components(name: str, anchor: str) -> None:
    """An interior colon is not reinterpreted as a new drive while comparing."""
    root = PureWindowsPath(f"{anchor}/{name}")
    assert_relative_matches(PureWindowsPath(f"{anchor}/{name}/leaf"), root)
    assert_relative_matches(root, root)


@pytest.mark.parametrize("path_flavour", [PurePosixPath, PureWindowsPath])
@pytest.mark.parametrize("root_flavour", [PurePosixPath, PureWindowsPath])
def test_relative_path_coerces_root_like_pathlib(
    path_flavour: type[PurePath], root_flavour: type[PurePath]
) -> None:
    """A different root flavour follows pathlib's normal argument conversion."""
    for path, root in (("C:/Root/Leaf", "C:/Root"), ("/a/b", "/a"), ("a/b", ".")):
        assert_relative_matches(path_flavour(path), root_flavour(root))


def test_relative_path_keeps_deep_names_and_spelling() -> None:
    """Long real module layouts preserve every component without canonicalizing."""
    root = PurePosixPath("/workspace", *(f"Level{i}" for i in range(100)))
    path = root / "α" / ".." / "Leaf.olean.private"
    assert_relative_matches(path, root)


@st.composite
def relative_cases(draw: st.DrawFn) -> tuple[PurePath, PurePath]:
    """Generate both related and unrelated paths with varied anchors/flavours."""
    flavour = draw(st.sampled_from([PurePosixPath, PureWindowsPath]))
    anchors = [".", "/", "//", "..", "C:", "C:/", "\\\\server\\share\\"]
    component = st.one_of(
        st.sampled_from(
            [".", "..", "", "a", "A", "ß", "α", "space name", "C:", "a:bar"]
        ),
        st.text(
            st.characters(blacklist_categories=["Cs"], blacklist_characters="/\\"),
            min_size=1,
            max_size=12,
        ),
    )
    root = flavour(
        draw(st.sampled_from(anchors)), *draw(st.lists(component, max_size=8))
    )
    if draw(st.booleans()):
        path = root.joinpath(*draw(st.lists(component, max_size=8)))
    else:
        path = flavour(
            draw(st.sampled_from(anchors)), *draw(st.lists(component, max_size=10))
        )
    return path, root


@given(relative_cases())
@settings(max_examples=500)
def test_relative_path_matches_pathlib_for_generated_paths(
    case: tuple[PurePath, PurePath],
) -> None:
    """Random names and ancestry combinations retain stdlib return/raise semantics."""
    assert_relative_matches(*case)


def test_lexical_containment_never_claims_physical_containment(tmp_path: Path) -> None:
    """The caller must still resolve each linked input before checking its root."""
    root = tmp_path / "project"
    root.mkdir()
    outside = tmp_path / "outside"
    outside.write_bytes(b"outside")
    linked = root / "input"
    linked.symlink_to(outside)
    assert paths.is_relative_path(linked, root)
    assert not paths.is_relative_path(linked.resolve(), root)
