"""Record actual captured inputs and compare their contents without running Lean.

This is freshness metadata, never proof authority. Locations and stat signatures
stay local; the manifest contains only logical roots, relative names and content
digests. Missing or unsupported provenance is unverified, not a match.
"""

import errno
import hashlib
import json
import os
import re
import secrets
import stat
import threading
import time
from collections import OrderedDict
from contextlib import closing
from pathlib import Path, PurePosixPath
from typing import Any, Literal, NotRequired, TypedDict

from glitnir.lean.paths import relative_path
from glitnir.lean.project_snapshot import (
    MAX_SNAPSHOT_FILES,
    MAX_TRAVERSAL_ENTRIES,
    ProjectSnapshot,
    _open_regular,
)
from glitnir.lean.replay_cache import MODULE_SUFFIXES

FORMAT = "glitnir.checked-inputs/v1"
MAX_MANIFEST = 64 * 1024**2
MAX_FILES = MAX_SNAPSHOT_FILES
MAX_BYTES = 32 * 1024**3
MAX_FILE_BYTES = 1024**3
VERIFY_SECONDS = 90
MAX_CACHE = 150_000
MAX_OPEN_DIRECTORIES = 32
MAX_TRACKED_DIRECTORIES = MAX_FILES
_CACHE: OrderedDict[str, tuple[tuple[int, ...], str]] = OrderedDict()
_LOCK = threading.Lock()

# Why a map cannot establish currentness. A map names reasons only from this
# closed set; any other word in a map file is shown as `UNSUPPORTED`.
LAKE_PROVENANCE = (
    "Lake build-input provenance is unverified; captured bytes are compared."
)
UNSAFE_PATH = "A captured input path could not be recorded safely."
UNRECORDED_COMPANION = "An unrecorded import companion exists; recheck it."
READS_FILES = (
    "This notebook reads files while it is checked, which Glitnir does not record."
)
UNSUPPORTED = "Checking-input provenance is unsupported."
_REASONS = frozenset((LAKE_PROVENANCE, UNSAFE_PATH, UNRECORDED_COMPANION, READS_FILES))
#: Lean forms that read files, directories, the environment or other modules
#: while elaborating. Outside a Lake project a check can reach only toolchain
#: and system files this way, which no map records; a notebook mentioning any
#: of them is never current. What a metaprogram reaches by other means is
#: outside what is tracked (the contract's trusted installed-system boundary).
_FILE_READING = re.compile(
    r"\b(?:include_str|include_bytes|IO\.FS|FS\.|IO\.Process|Process\."
    r"|System\.FilePath|FilePath\.|readFile|readBinFile|readDir|pathExists"
    r"|Handle\.mk|getEnv|importModules|readModuleData|withImportModules)"
)


def reads_files(text: str) -> bool:
    """Whether a checked source names a form that reads unrecorded inputs."""
    return _FILE_READING.search(text) is not None


class InputFile(TypedDict):
    """One actual input, named within a portable root."""

    name: str
    root: str
    path: str
    digest: str


class InputManifest(TypedDict):
    """The input map recorded by an explicit check."""

    format: str
    header: str
    modules: list[str]
    files: list[InputFile]
    unsupported: list[str]
    inventory: dict[str, str]


class InputVerification(TypedDict):
    """A bounded comparison of the recorded files with their current bytes."""

    status: Literal["matched", "changed", "unverified"]
    message: str
    files: int
    hashed_bytes: int
    observed_sha256: NotRequired[str]
    inputs_match: bool | None


def manifest_path(source: Path) -> Path:
    """Name the companion input map; normal check CLI calls never write it."""
    return source.with_suffix(".glitnir-inputs.json")


def unsupported_reason(manifest: InputManifest) -> str | None:
    """Return the first reason the map gives, from the closed set, or None."""
    if not manifest["unsupported"]:
        return None
    first = manifest["unsupported"][0]
    return first if first in _REASONS else UNSUPPORTED


def _relative(value: Any) -> bool:
    return (
        isinstance(value, str)
        and bool(value)
        and len(value) <= 4096
        and "\\" not in value
        and "\x00" not in value
        and not PurePosixPath(value).is_absolute()
        and all(part not in ("", ".", "..") for part in value.split("/"))
    )


def _sha(value: Any) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(c in "0123456789abcdef" for c in value)
    )


def valid_manifest(value: Any) -> bool:
    """Validate the bounded map before resolving any of its paths."""
    if not isinstance(value, dict) or set(value) != {
        "format",
        "header",
        "modules",
        "files",
        "unsupported",
        "inventory",
    }:
        return False
    if value["format"] != FORMAT or not _sha(value["header"]):
        return False
    if (
        not isinstance(value["modules"], list)
        or len(value["modules"]) > MAX_FILES
        or not all(isinstance(m, str) and 0 < len(m) <= 1024 for m in value["modules"])
    ):
        return False
    if (
        not isinstance(value["unsupported"], list)
        or len(value["unsupported"]) > MAX_FILES
        or not all(isinstance(m, str) and len(m) <= 4096 for m in value["unsupported"])
    ):
        return False
    inventory = value["inventory"]
    if (
        not isinstance(inventory, dict)
        or not set(inventory) <= {"toolchain", "project"}
        or not all(_sha(digest) for digest in inventory.values())
    ):
        return False
    files = value["files"]
    if not isinstance(files, list) or not 1 <= len(files) <= MAX_FILES:
        return False
    seen = set()
    for item in files:
        if (
            not isinstance(item, dict)
            or set(item) != {"name", "root", "path", "digest"}
            or not _relative(item["name"])
            or item["root"] not in ("project", "toolchain")
            or not _relative(item["path"])
            or not (_sha(item["digest"]) or item["digest"] == "absent")
            or item["name"] in seen
        ):
            return False
        seen.add(item["name"])
    return "toolchain/bin/lean" in seen


def _open_directory(path: Path) -> int:
    """Open the directory `path` names, refusing any link that appears later.

    The path is resolved once, so a notebook under a linked folder (macOS
    ``/tmp``, a linked checkout, a container mount) is found; each component
    of that resolution is then opened without following links, pinning it.
    """
    try:
        absolute = path.resolve(strict=True)
    except RuntimeError as error:  # a link loop, on Python before 3.13
        raise OSError(errno.ELOOP, "A directory link loops") from error
    directory = os.open(absolute.anchor, os.O_RDONLY | os.O_DIRECTORY)
    try:
        for component in absolute.parts[1:]:
            child = os.open(
                component,
                os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                dir_fd=directory,
            )
            os.close(directory)
            directory = child
        return directory
    except BaseException:
        os.close(directory)
        raise


def _read_at(directory: int, name: str) -> tuple[bytes, tuple[int, ...]]:
    fd = os.open(name, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW, dir_fd=directory)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode) or before.st_size > MAX_MANIFEST:
            raise ValueError("Checked-input map is not a bounded regular file")
        data = stream.read(MAX_MANIFEST + 1)
        if len(data) > MAX_MANIFEST or _signature(
            os.fstat(stream.fileno())
        ) != _signature(before):
            raise ValueError("Checked-input map changed while being read")
        if _signature(
            os.stat(name, dir_fd=directory, follow_symlinks=False)
        ) != _signature(before):
            raise ValueError("Checked-input map was replaced while being read")
        return data, _signature(before)


def load_manifest(source: Path) -> InputManifest | None:
    """Read an input map or return None for absent, foreign or malformed data."""
    try:
        directory = _open_directory(source.parent)
        try:
            data, _ = _read_at(directory, manifest_path(source).name)
            value = json.loads(data)
            return value if valid_manifest(value) else None
        finally:
            os.close(directory)
    except (OSError, ValueError, RecursionError):
        return None


def _entry_signature(directory: int, name: str) -> tuple[int, ...] | None:
    """Return what is at `name` itself (a link is not followed), or None."""
    try:
        return _signature(os.stat(name, dir_fd=directory, follow_symlinks=False))
    except FileNotFoundError:
        return None


def save_manifest(source: Path, manifest: InputManifest) -> None:
    """Publish the map durably before results, using a pinned directory descriptor.

    The map is a regenerable cache: whatever holds its name (a map of another
    format, a malformed file, a link) is replaced, never read or followed.
    """
    if not valid_manifest(manifest):
        raise ValueError("Invalid checked-input map")
    encoded = json.dumps(manifest, sort_keys=True).encode()
    if len(encoded) > MAX_MANIFEST:
        raise ValueError("Checked-input map exceeds its size limit")
    target = manifest_path(source)
    directory = _open_directory(target.parent)
    temporary = ".glitnir-inputs-" + secrets.token_hex(16)
    created = False
    try:
        previous = _entry_signature(directory, target.name)
        fd = os.open(
            temporary,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW,
            0o644,  # less the umask, like the records beside it
            dir_fd=directory,
        )
        created = True
        with os.fdopen(fd, "wb") as stream:
            stream.write(encoded)
            stream.flush()
            os.fsync(stream.fileno())
        current = _entry_signature(directory, target.name)
        if current != previous:
            raise ValueError("Checked-input map changed before publication")
        check = _open_directory(target.parent)
        try:
            if _signature(os.fstat(check))[:2] != _signature(os.fstat(directory))[:2]:
                raise ValueError("Notebook directory changed before publication")
        finally:
            os.close(check)
        os.replace(temporary, target.name, src_dir_fd=directory, dst_dir_fd=directory)
        created = False
        try:
            os.fsync(directory)
        except OSError:
            pass  # some file systems cannot sync a directory; the map is replaced
        check = _open_directory(target.parent)
        try:
            if _signature(os.fstat(check))[:2] != _signature(os.fstat(directory))[:2]:
                raise ValueError("Notebook directory changed during publication")
        finally:
            os.close(check)
    finally:
        if created:
            os.unlink(temporary, dir_fd=directory)
        os.close(directory)


def discard_manifest(source: Path) -> None:
    """Remove the map beside `source`, so no later result is compared with it.

    A check whose map could not be recorded or published removes the earlier
    one: its results then read as unverified, never as judged by stale inputs.
    """
    directory = _open_directory(manifest_path(source).parent)
    try:
        os.unlink(manifest_path(source).name, dir_fd=directory)
    except FileNotFoundError:
        pass
    finally:
        os.close(directory)


def identity(manifest: InputManifest) -> str:
    """Digest the portable input map, never local filesystem metadata."""
    return hashlib.sha256(
        FORMAT.encode() + b"\0" + json.dumps(manifest, sort_keys=True).encode()
    ).hexdigest()


def _entry(name: str, original: Path, digest: str, roots: dict[str, Path]) -> InputFile:
    for label, root in roots.items():
        try:
            relative = relative_path(original.absolute(), root.absolute()).as_posix()
        except ValueError:
            continue
        if _relative(relative):
            return {"name": name, "root": label, "path": relative, "digest": digest}
    raise ValueError("A captured input is outside the recorded roots")


def _signature(info: os.stat_result) -> tuple[int, ...]:
    return (
        info.st_dev,
        info.st_ino,
        info.st_mode,
        info.st_size,
        info.st_mtime_ns,
        info.st_ctime_ns,
        info.st_nlink,
    )


class _ReadPaths:
    """Reuse a bounded set of pinned parents during one comparison only.

    Every ancestor is opened without following links. Eviction/reopening checks
    its recorded identity; the final reverse walk rechecks each child binding
    before its ancestors. Directory timestamps belong to inventory scans, not
    unrelated ancestor directories such as /tmp.
    """

    def __init__(self, deadline: float, cancel: threading.Event | None = None) -> None:
        self._deadline = deadline
        self._cancel = cancel
        self._fds: OrderedDict[Path, int] = OrderedDict()
        self._identities: dict[Path, tuple[int, int, int]] = {}
        self._aliases: list[tuple[Path, Path, Path]] = []

    @property
    def cancelled(self) -> bool:
        """Whether the owning background generation has been superseded."""
        return self._cancel is not None and self._cancel.is_set()

    @staticmethod
    def _identity(info: os.stat_result) -> tuple[int, int, int]:
        return info.st_dev, info.st_ino, info.st_mode

    def directory(self, path: Path) -> int:
        """Return a pinned parent, rejecting replacements even after eviction."""
        if self.cancelled or time.monotonic() >= self._deadline:
            raise ValueError("Input comparison exceeded its time limit")
        path = path.absolute()
        if path in self._fds:
            self._fds.move_to_end(path)
            return self._fds[path]
        missing = []
        ancestor = path
        while ancestor not in self._fds:
            if self.cancelled or time.monotonic() >= self._deadline:
                raise ValueError("Input comparison exceeded its time limit")
            missing.append(ancestor)
            if ancestor.parent == ancestor:
                break
            ancestor = ancestor.parent
        parent = self._fds.get(ancestor)
        if parent is not None:
            self._fds.move_to_end(ancestor)
        flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
        for selected in reversed(missing):
            if self.cancelled or time.monotonic() >= self._deadline:
                raise ValueError("Input comparison exceeded its time limit")
            name = selected.anchor if parent is None else selected.name
            fd = os.open(name, flags, dir_fd=parent)
            try:
                identity = self._identity(os.fstat(fd))
                current = os.stat(name, dir_fd=parent, follow_symlinks=False)
                if identity != self._identity(
                    current
                ) or identity != self._identities.get(selected, identity):
                    raise ValueError(
                        "An input directory was replaced during comparison"
                    )
                if (
                    selected not in self._identities
                    and len(self._identities) >= MAX_TRACKED_DIRECTORIES
                ):
                    raise ValueError("Input comparison exceeded its directory limit")
                self._identities[selected] = identity
                self._fds[selected] = fd
            except BaseException:
                os.close(fd)
                raise
            while len(self._fds) > MAX_OPEN_DIRECTORIES:
                _, expired = self._fds.popitem(last=False)
                os.close(expired)
            parent = fd
        return self._fds[path]

    def open(self, path: Path) -> int:
        """Open a leaf without following links through its pinned parent."""
        return os.open(
            path.name,
            os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW,
            dir_fd=self.directory(path.parent),
        )

    def stat(self, path: Path) -> os.stat_result:
        """Inspect the leaf itself, refusing replacement with a link."""
        return os.stat(
            path.name, dir_fd=self.directory(path.parent), follow_symlinks=False
        )

    def alias(self, path: Path, toolchain: Path) -> Path:
        """Keep the original input binding when following a toolchain link."""
        target = _toolchain_alias(path, toolchain)
        self._aliases.append((path, toolchain, target))
        return target

    def verify(self) -> None:
        """Recheck alias destinations and original directory bindings."""
        for path, toolchain, target in self._aliases:
            if self.cancelled or time.monotonic() >= self._deadline:
                raise ValueError("Input comparison exceeded its time limit")
            if _toolchain_alias(path, toolchain) != target:
                raise ValueError("A toolchain link changed during comparison")
        for path, identity in reversed(list(self._identities.items())):
            if self.cancelled or time.monotonic() >= self._deadline:
                raise ValueError("Input comparison exceeded its time limit")
            parent = None if path.parent == path else self.directory(path.parent)
            current = os.stat(
                path.anchor if parent is None else path.name,
                dir_fd=parent,
                follow_symlinks=False,
            )
            if identity != self._identity(current):
                raise ValueError("An input directory changed during comparison")

    def close(self) -> None:
        """Release all remaining descriptors on success, mismatch or exception."""
        while self._fds:
            _, fd = self._fds.popitem()
            os.close(fd)


def _toolchain_alias(path: Path, toolchain: Path) -> Path:
    """Resolve a link inside the installed toolchain, which must stay inside it.

    Stock toolchains (the Linux vendor distribution) link libraries within
    themselves. The toolchain is a trusted install, so such a link is compared
    by its target's bytes; a link that leaves it is refused.
    """
    try:
        target = path.resolve(strict=True)
    except RuntimeError as error:
        raise ValueError("a toolchain link could not be resolved") from error
    if not target.is_relative_to(toolchain):
        raise ValueError("a toolchain link leaves the toolchain")
    return target


def _digest(
    path: Path,
    deadline: float,
    remaining: int,
    paths: _ReadPaths,
    toolchain: Path | None = None,
) -> tuple[str, tuple[int, ...], int, Path]:
    """Hash through descriptors, refusing links, replacement and mid-read writes.

    With `toolchain`, a link inside it is followed once (`_toolchain_alias`).
    Returns the digest, the signature and bytes read of the file actually
    read, and its path.
    """
    if paths.cancelled or time.monotonic() >= deadline:
        raise ValueError("Input comparison exceeded its time limit")
    try:
        fd = paths.open(path)
    except OSError as error:
        if error.errno not in (errno.ELOOP, errno.ENOTDIR) or toolchain is None:
            raise
        return _digest(paths.alias(path, toolchain), deadline, remaining, paths)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        signature = _signature(before)
        if not stat.S_ISREG(before.st_mode) or before.st_size > min(
            MAX_FILE_BYTES, remaining
        ):
            raise ValueError("Input comparison exceeded its file or byte limit")
        key = str(path.absolute())
        with _LOCK:
            cached = _CACHE.get(key)
            if cached and cached[0] == signature:
                _CACHE.move_to_end(key)
        read = 0
        if cached and cached[0] == signature:
            digest = cached[1]
        else:
            hasher = hashlib.sha256()
            while chunk := stream.read(1024 * 1024):
                read += len(chunk)
                if (
                    read > min(MAX_FILE_BYTES, remaining)
                    or paths.cancelled
                    or time.monotonic() >= deadline
                ):
                    raise ValueError("Input comparison exceeded its byte or time limit")
                hasher.update(chunk)
            digest = hasher.hexdigest()
        if _signature(os.fstat(stream.fileno())) != signature:
            raise ValueError("An input changed while being read")
        if _signature(paths.stat(path)) != signature:
            raise ValueError("An input was replaced while being read")
        with _LOCK:
            _CACHE[key] = (signature, digest)
            _CACHE.move_to_end(key)
            while len(_CACHE) > MAX_CACHE:
                _CACHE.popitem(last=False)
        return digest, signature, read, path


def verify(
    manifest: InputManifest | None,
    roots: dict[str, Path],
    *,
    cancel: threading.Event | None = None,
) -> InputVerification:
    """Compare only recorded inputs; never invoke Lean, Lake or project code."""
    result: InputVerification = {
        "status": "unverified",
        "message": "Actual checking inputs have not been recorded.",
        "files": 0,
        "hashed_bytes": 0,
        "inputs_match": None,
    }
    if manifest is None or not valid_manifest(manifest):
        return result
    deadline = time.monotonic() + VERIFY_SECONDS
    observations: list[tuple[Path, tuple[int, ...] | None]] = []
    total = 0
    try:
        # Each root is resolved once (a linked checkout or /tmp); below it,
        # every component is opened without following links.
        try:
            roots = {label: root.resolve(strict=True) for label, root in roots.items()}
        except (OSError, RuntimeError) as error:
            raise ValueError("a recorded input root could not be found") from error
        with closing(_ReadPaths(deadline, cancel)) as paths:
            inventories = {
                label: _inventory(roots[label], label, deadline, paths)
                for label in manifest["inventory"]
            }
            if inventories != manifest["inventory"]:
                result.update(
                    {
                        "status": "changed",
                        "inputs_match": False,
                        "message": "The checking input inventory changed.",
                        "observed_sha256": hashlib.sha256(
                            json.dumps(inventories, sort_keys=True).encode()
                        ).hexdigest(),
                    }
                )
                return result
            for item in manifest["files"]:
                root = roots.get(item["root"])
                if root is None:
                    raise ValueError("A recorded input root is unavailable")
                path = root / item["path"]
                try:
                    digest, signature, read, path = _digest(
                        path,
                        deadline,
                        MAX_BYTES - total,
                        paths,
                        root if item["root"] == "toolchain" else None,
                    )
                    total += signature[3]
                    result["hashed_bytes"] += read
                except FileNotFoundError:
                    digest, signature = "absent", None
                observations.append((path, signature))
                result["files"] += 1
                if digest != item["digest"]:
                    result.update(
                        {
                            "status": "changed",
                            "inputs_match": False,
                            "message": "A recorded checking input changed.",
                            "observed_sha256": hashlib.sha256(
                                (item["name"] + "\0" + digest).encode()
                            ).hexdigest(),
                        }
                    )
                    return result
            for path, signature in observations:
                if paths.cancelled or time.monotonic() >= deadline:
                    raise ValueError("Input comparison exceeded its time limit")
                try:
                    info = paths.stat(path)
                except FileNotFoundError:
                    if signature is not None:
                        raise ValueError("An input disappeared during comparison")
                    continue
                if signature is None or _signature(info) != signature:
                    raise ValueError("An input changed during comparison")
            if inventories != {
                label: _inventory(roots[label], label, deadline, paths)
                for label in inventories
            }:
                raise ValueError(
                    "The checking input inventory changed during comparison"
                )

            paths.verify()
    except (OSError, ValueError, KeyError) as error:
        result["message"] = f"Checking inputs could not be verified: {error}."
        return result
    result.update(
        {
            "status": "matched",
            "inputs_match": True,
            "message": "Recorded checking inputs match their current bytes.",
        }
    )
    if "project" in roots:
        result["status"] = "unverified"
        result["message"] = (
            "Lake build-input provenance is unverified; captured bytes match."
        )
    elif (reason := unsupported_reason(manifest)) is not None:
        result["status"] = "unverified"
        result["message"] = reason
    return result


def _inventory(root: Path, label: str, deadline: float, handles: _ReadPaths) -> str:
    """Guard bounded membership with directory signatures and nofollow traversal."""
    names: list[str] = []
    start = root / "lib" if label == "toolchain" else root
    pending = [(start, "lib" if label == "toolchain" else "")]
    observed: list[tuple[Path, tuple[int, ...]]] = []
    visited = 0
    while pending:
        if handles.cancelled or time.monotonic() >= deadline:
            raise ValueError("Checking input inventory exceeded its time limit")
        parent, relative_parent = pending.pop()
        directory = handles.directory(parent)
        before = _signature(os.fstat(directory))
        with os.scandir(directory) as entries:
            for entry in entries:
                visited += 1
                if (
                    handles.cancelled
                    or visited > MAX_TRAVERSAL_ENTRIES
                    or time.monotonic() >= deadline
                ):
                    raise ValueError(
                        "Input inventory exceeded its time or traversal limit"
                    )
                relative = (
                    f"{relative_parent}/{entry.name}" if relative_parent else entry.name
                )
                # Match Path.suffix, including extensionless dotfiles.
                prefix, _, ending = entry.name.rpartition(".")
                suffix = "." + ending if prefix else ""
                if entry.is_dir(follow_symlinks=False):
                    ignored = entry.name in (
                        ".git",
                        ".venv",
                        "node_modules",
                        "__pycache__",
                    )
                    lake_build = entry.name == "build" and parent.name == ".lake"
                    if not ignored and not lake_build:
                        pending.append((parent / entry.name, relative))
                elif (
                    suffix not in (".a", ".ilean", ".tbd")
                    if label == "toolchain"
                    else suffix == ".lean"
                    or entry.name
                    in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")
                ):
                    names.append(relative)
                    if len(names) > MAX_FILES:
                        raise ValueError(
                            "Checking input inventory exceeds its file limit"
                        )
        if before != _signature(os.fstat(directory)):
            raise ValueError("Checking input directory changed during traversal")
        observed.append((parent, before))
    for path, before in observed:
        if handles.cancelled or time.monotonic() >= deadline:
            raise ValueError("Checking input inventory exceeded its time limit")
        if before != _signature(os.fstat(handles.directory(path))):
            raise ValueError("Checking input directory changed during traversal")
    return _inventory_digest(names)


def _inventory_digest(paths: list[str]) -> str:
    return hashlib.sha256(json.dumps(sorted(paths)).encode()).hexdigest()


def record(
    snapshot: ProjectSnapshot,
    source: Path,
    header: str,
    *,
    text: str,
    cancel: threading.Event | None = None,
) -> InputManifest:
    """Build a portable map from the actual capture, refusing unknown provenance.

    `text` is the checked source: one that reads files while it elaborates
    has inputs no capture records.
    """
    files: dict[str, InputFile] = {}
    unsupported: list[str] = []
    deadline = time.monotonic() + VERIFY_SECONDS

    def guard() -> None:
        if time.monotonic() >= deadline or (cancel is not None and cancel.is_set()):
            raise ValueError("Input provenance recording was cancelled or timed out")

    if "project" in snapshot.input_roots:
        unsupported.append(LAKE_PROVENANCE)
    elif reads_files(text):
        unsupported.append(READS_FILES)
    for name, original in snapshot.originals.items():
        guard()
        # The checked source is bound by each saved claim's exact prefix.
        try:
            item = _entry(name, original, snapshot.digests[name], snapshot.input_roots)
            if not (
                name.startswith("sources/") and original.absolute() == source.absolute()
            ):
                files[name] = item

        except (OSError, ValueError, UnicodeError):
            unsupported.append(UNSAFE_PATH)
    # Companions may be absent from setup-file yet appear later. Observe their
    # absence too; additions must invalidate rather than extend a known map.
    for name, original in snapshot.originals.items():
        guard()
        if name.startswith("artifacts/") and name.endswith(".olean"):
            for suffix in MODULE_SUFFIXES:
                guard()
                companion = Path(str(original)[:-6] + suffix)
                key = name[:-6] + suffix
                if key not in files:
                    try:
                        fd = _open_regular(companion)
                    except FileNotFoundError:
                        try:
                            files[key] = _entry(
                                key, companion, "absent", snapshot.input_roots
                            )
                        except ValueError:
                            unsupported.append(UNSAFE_PATH)
                    except (OSError, ValueError):
                        unsupported.append(UNSAFE_PATH)
                    else:
                        os.close(fd)
                        unsupported.append(UNRECORDED_COMPANION)
    inventory = {}
    for label, root in snapshot.input_roots.items():
        paths = []
        for name, original in snapshot.originals.items():
            guard()
            if (
                name.startswith("toolchain/lib/")
                if label == "toolchain"
                else name.startswith("sources/")
            ):
                paths.append(relative_path(original, root).as_posix())
        inventory[label] = _inventory_digest(paths)
    guard()
    return {
        "format": FORMAT,
        "header": header,
        "modules": sorted(snapshot.setup.get("importArts", {})),
        "files": [files[key] for key in sorted(files)],
        "unsupported": sorted(set(unsupported)),
        "inventory": inventory,
    }
