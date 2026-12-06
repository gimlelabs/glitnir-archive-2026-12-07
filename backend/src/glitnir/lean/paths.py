"""Lexical path operations; filesystem validation remains with each caller."""

from pathlib import PurePath, PureWindowsPath
from typing import TypeVar

_Path = TypeVar("_Path", bound=PurePath)


def is_relative_path(path: PurePath, root: PurePath) -> bool:
    """Return pathlib's lexical containment predicate without ancestor walks.

    This performs no filesystem validation. Callers must still resolve input
    links and validate live bindings at their existing boundaries. Windows keeps
    its native drive and case rules through the standard-library implementation.
    """
    if isinstance(path, PureWindowsPath):
        return path.is_relative_to(root)
    base = path.with_segments(root)
    prefix = base.parts
    return path.anchor == base.anchor and path.parts[: len(prefix)] == prefix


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
