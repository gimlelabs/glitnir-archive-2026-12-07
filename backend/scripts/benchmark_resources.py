"""Bounded Linux process-tree observations for the opt-in checker benchmark.

This never signals a process. PID/birth identities grant observation only. CPU
uses each process's own counters, not its children's counters. Sampled RSS sums
count shared pages more than once and cannot bound an unsampled physical peak.
"""

from __future__ import annotations

import os
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class _Process:
    """The small subset of kernel stat data needed for diagnostic accounting."""

    pid: int
    parent: int
    start: int
    cpu: int
    rss: int
    name: str
    state: str

    @property
    def identity(self) -> tuple[int, int]:
        """Pair a PID with its birth counter, preventing reuse confusion."""
        return self.pid, self.start


def _read_process(pid: int, root: Path, page_size: int) -> _Process:
    """Parse bounded proc data, allowing whitespace/parentheses in comm."""
    with (root / str(pid) / "stat").open() as stream:
        text = stream.read(16385)
    delimiter = text.rfind(")")
    if len(text) > 16384 or delimiter < 0 or not text.startswith(f"{pid} ("):
        raise ValueError("Invalid process stat header")
    fields = text[delimiter + 2 :].split()
    if len(fields) < 22:
        raise ValueError("Truncated process stat data")
    parent, user, system, start, pages = (
        int(fields[index]) for index in (1, 11, 12, 19, 21)
    )
    if min(parent, user, system, start, pages) < 0:
        raise ValueError("Negative process stat counter")
    return _Process(
        pid,
        parent,
        start,
        user + system,
        pages * page_size,
        text[len(str(pid)) + 2 : delimiter],
        fields[0],
    )


class LinuxProcessTree:
    """Retain bounded aggregate observations of one birth-pinned process family."""

    def __init__(
        self,
        root_pid: int,
        *,
        proc_root: Path = Path("/proc"),
        page_size: int | None = None,
        ticks_per_second: int | None = None,
        interval: float = 0.25,
        max_seen: int = 65536,
        max_table_entries: int = 65536,
    ) -> None:
        """Bind the root now, before a caller can reap and reuse its PID."""
        self._proc = proc_root
        self._page_size = page_size or int(os.sysconf("SC_PAGE_SIZE"))
        self._ticks = ticks_per_second or int(os.sysconf("SC_CLK_TCK"))
        if (
            min(self._page_size, self._ticks, max_seen, max_table_entries) <= 0
            or interval < 0
        ):
            raise ValueError("Invalid process observation bounds")
        self._interval = interval
        self._max_seen = max_seen
        self._max_table = max_table_entries
        self._lock = threading.Lock()
        self._next_sample = 0.0
        self._read_errors = 0
        self._samples = 0
        self._peak_rss = 0
        self._peak_lean_rss = 0
        self._peak_processes = 0
        self._peak_lean_processes = 0
        self._cpu_lean = 0
        self._cpu_other = 0
        self._last_cpu: dict[tuple[int, int], int] = {}
        self._root = self._read(root_pid)
        if self._root is not None:
            # Exclude CPU predating monitor creation for an already-live root.
            self._last_cpu[self._root.identity] = self._root.cpu

    def _read(self, pid: int) -> _Process | None:
        try:
            return _read_process(pid, self._proc, self._page_size)
        except (FileNotFoundError, ProcessLookupError):
            return None  # Disappearing children are normal, not parse failures.
        except (OSError, ValueError):
            self._read_errors += 1
            return None

    def _table(self) -> dict[int, _Process]:
        result = {}
        visited = 0
        for entry in self._proc.iterdir():
            if not entry.name.isascii() or not entry.name.isdecimal():
                continue
            visited += 1
            if visited > self._max_table:
                raise RuntimeError("Process observation table limit exceeded")
            process = self._read(int(entry.name))
            if process is not None:
                result[process.pid] = process
        return result

    def sample(self, *, force: bool = False) -> None:
        """Observe current descendants and already-seen reparented children."""
        with self._lock:
            if self._root is None:
                return
            now = time.monotonic()
            if not force and now < self._next_sample:
                return
            self._next_sample = now + self._interval
            table = self._table()
            children: dict[int, list[int]] = {}
            for process in table.values():
                children.setdefault(process.parent, []).append(process.pid)
            pending = [
                pid
                for pid, start in self._last_cpu
                if pid in table and table[pid].start == start
            ]
            owned: set[int] = set()
            while pending:
                pid = pending.pop()
                if pid in owned:
                    continue
                owned.add(pid)
                pending.extend(children.get(pid, []))
            rss = lean_rss = lean_processes = 0
            for pid in owned:
                process = table[pid]
                identity = process.identity
                if (
                    identity not in self._last_cpu
                    and len(self._last_cpu) >= self._max_seen
                ):
                    raise RuntimeError("Process observation identity limit exceeded")
                previous = self._last_cpu.get(identity, 0)
                delta = max(0, process.cpu - previous)
                self._last_cpu[identity] = max(process.cpu, previous)
                if process.name == "lean":
                    self._cpu_lean += delta
                    lean_rss += process.rss
                    if process.state not in ("Z", "X", "x"):
                        lean_processes += 1
                else:
                    self._cpu_other += delta
                rss += process.rss
            self._samples += 1
            self._peak_rss = max(self._peak_rss, rss)
            self._peak_lean_rss = max(self._peak_lean_rss, lean_rss)
            self._peak_processes = max(self._peak_processes, len(owned))
            self._peak_lean_processes = max(self._peak_lean_processes, lean_processes)

    def summary(self) -> dict[str, Any]:
        """Report aggregates and whether observed descendants are still running."""
        with self._lock:
            remaining = 0
            unresolved = 0
            for identity in self._last_cpu:
                if self._root is not None and identity == self._root.identity:
                    continue
                try:
                    process = _read_process(identity[0], self._proc, self._page_size)
                except (FileNotFoundError, ProcessLookupError):
                    continue
                except (OSError, ValueError):
                    self._read_errors += 1
                    unresolved += 1
                    continue
                if process.identity == identity and process.state not in (
                    "Z",
                    "X",
                    "x",
                ):
                    remaining += 1
            return {
                "root_identity_bound": self._root is not None,
                "sample_count": self._samples,
                "observed_processes": len(self._last_cpu),
                "observed_cpu_s": (self._cpu_lean + self._cpu_other) / self._ticks,
                "observed_lean_cpu_s": self._cpu_lean / self._ticks,
                "sampled_max_rss_sum_bytes": self._peak_rss,
                "sampled_max_lean_rss_sum_bytes": self._peak_lean_rss,
                "max_processes": self._peak_processes,
                "sampled_max_lean_processes": self._peak_lean_processes,
                "remaining_observed_descendants": remaining,
                "unresolved_observed_descendants": unresolved,
                "read_errors": self._read_errors,
                "sampling_interval_s": self._interval,
                "scope": (
                    "owned ancestry, retained PID/birth; comm=lean classifies Lean"
                ),
                "limitations": (
                    "CPU lower bound; RSS duplicates shared pages and misses peaks"
                ),
            }
