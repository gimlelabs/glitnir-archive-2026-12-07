"""Lexical path operations; filesystem validation remains with each caller."""

from pathlib import PurePath, PureWindowsPath
from typing import TypeVar

_Path = TypeVar("_Path", bound=PurePath)


def relative_path(path: _Path, root: PurePath) -> _Path:
    """Return ``path.relative_to(root)`` with a POSIX component-prefix fast path.

    This is only the default lexical operation (no ``walk_up``). Windows paths
    retain pathlib's drive/case parsing. No links are resolved, no containment
    on disk is established and no validation result is cached here.
    """
    if isinstance(path, PureWindowsPath):
        return path.relative_to(root)
    base = path.with_segments(root)
    parts = path.parts
    prefix = base.parts
    # POSIX component equality preserves spelling, dot components and distinct
    # '/' versus '//' anchors. In particular, '.' cannot contain '/absolute'.
    if path.anchor != base.anchor or parts[: len(prefix)] != prefix:
        raise ValueError(f"{str(path)!r} is not in the subpath of {str(base)!r}")
    return path.with_segments(*parts[len(prefix) :])
