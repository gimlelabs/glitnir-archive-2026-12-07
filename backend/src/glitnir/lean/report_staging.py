"""Sparse reference namespaces; candidate replay keeps its exact leaf layout."""

import os
import stat
import threading
import time
from pathlib import Path

from glitnir.lean.project_snapshot import (
    MAX_SNAPSHOT_FILES,
    MAX_TRAVERSAL_ENTRIES,
    ProjectSnapshot,
    SnapshotError,
    module_path,
)


def reference_tree(
    snapshot: ProjectSnapshot,
    destination: Path,
    module: str,
    *,
    cancel: threading.Event,
    deadline: float,
) -> None:
    """Alias complete frozen subtrees outside the own module's real ancestors.

    Inventory the private snapshot without following links. Only recorded artifact
    leaves may be links; each must point exactly to its captured CAS file. Empty
    package namespaces are not introduced. The own branch
    is created before aliases, so a filesystem name collision fails exclusively
    instead of letting an own-module copy follow an alias into frozen data.
    """

    def check() -> None:
        if cancel.is_set():
            raise SnapshotError("Project check cancelled while staging reports.")
        if time.monotonic() >= deadline:
            raise SnapshotError("Project check timed out while staging reports.")

    check()
    children: dict[Path, list[tuple[Path, bool]]] = {}
    pending = [Path()]
    seen: set[str] = set()
    visited = 0
    while pending:
        check()
        parent = pending.pop()
        entries = []
        with os.scandir(snapshot.artifacts / parent) as listing:
            for entry in listing:
                check()
                visited += 1
                if visited > MAX_TRAVERSAL_ENTRIES:
                    raise SnapshotError(
                        "The reference artifact traversal limit was exceeded."
                    )
                relative = parent / entry.name
                directory = entry.is_dir(follow_symlinks=False)
                if directory:
                    pending.append(relative)
                else:
                    name = f"artifacts/{relative.as_posix()}"
                    if not entry.is_symlink() or name not in snapshot.digests:
                        raise SnapshotError("The reference artifact inventory changed.")
                    stored = snapshot.stored(name, snapshot.digests[name])
                    if stored is None or os.readlink(entry.path) != str(stored):
                        raise SnapshotError(
                            "A reference artifact's stored target changed."
                        )
                    seen.add(name)
                    if len(seen) > MAX_SNAPSHOT_FILES:
                        raise SnapshotError(
                            "The reference artifact file limit was exceeded."
                        )
                entries.append((relative, directory))
        children[parent] = entries
    expected = {name for name in snapshot.digests if name.startswith("artifacts/")}
    if seen != expected:
        raise SnapshotError("The reference artifact inventory is incomplete.")
    # Children were inventoried after their parents. Retain only namespaces that
    # contain a captured file, preserving Lean's first-root package selection.
    nonempty: set[Path] = set()
    for parent, entries in reversed(list(children.items())):
        check()
        if any(
            not directory or relative in nonempty for relative, directory in entries
        ):
            nonempty.add(parent)

    real: dict[Path, tuple[int, int]] = {}
    own = module_path(module).parent
    for relative in (Path(), *reversed(own.parents), own):
        check()
        if relative in real:
            continue
        target = destination / relative
        if relative != Path():
            target.mkdir()
        info = target.lstat()
        if not stat.S_ISDIR(info.st_mode):
            raise SnapshotError("The reference own-module directory changed.")
        real[relative] = (info.st_dev, info.st_ino)

    pending = [Path()]
    while pending:
        check()
        parent = pending.pop()
        info = (destination / parent).lstat()
        if not stat.S_ISDIR(info.st_mode) or (info.st_dev, info.st_ino) != real[parent]:
            raise SnapshotError("The reference own-module directory changed.")
        for relative, directory in children.get(parent, []):
            check()
            if directory and relative not in nonempty:
                continue
            if directory and relative in real:
                pending.append(relative)
            else:
                (destination / relative).symlink_to(
                    snapshot.artifacts / relative, target_is_directory=directory
                )
    check()
