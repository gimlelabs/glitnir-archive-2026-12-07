# Lexical path calculations

`glitnir.lean.paths.relative_path` implements the default, non-`walk_up`
`path.relative_to(root)` operation with a POSIX component-prefix comparison.
It converts the root through the path's public `with_segments` API, checks
anchors and complete components, then returns the remaining components in the
same path type. Windows paths use pathlib directly, preserving its drive, UNC,
case and interior-colon parsing rules.

This helper performs no filesystem I/O and retains no state. It does not resolve
links, establish real containment, validate a stored path or cache a validation.
An absolute path is distinct from an empty relative root, `/` from `//`, and a
component prefix such as `project` from its sibling `project-other`. Lexical `..`
components remain lexical; callers keep their existing rejection/validation.

The fast path is used only for four relative-name calculations:

- Actual-input map entries.
- Actual-input inventory names.
- Snapshot destination names relative to the snapshot root.
- Dependency names relative to the frozen artifacts during report-tree creation.

`is_relative_path` implements the corresponding lexical boolean predicate. It is
used at three snapshot root guards after the original filesystem resolution:
each stored input, prepared configuration and resolved toolchain library. Every
`resolve` call stays at the same point and frequency, including the lazy per-root
checks for a stored input. The predicate alone does not establish physical
containment: a symlink can be lexically inside a project and resolve outside it.

No-follow opens, regular-file/type checks, directory identity and final binding validation,
fresh hashing, output limits, deadlines, cancellation and replay provenance are
unchanged. The separate reference-tree layout optimization is described in
[reference report staging](reference-report-staging.md). Persisted input-map names
and identities must remain byte-for-byte compatible.

Tests compare exact return spelling, path type and `ValueError` behavior against
pathlib for fixed and generated paths. They cover empty roots, anchors, deep
names, dots, Unicode, prefix collisions, mixed path flavours, drive-relative and
UNC paths, and interior drive-like components. Input-map regressions separately
retain portable-name rejection and first-usable-root selection.
The same fixed/generated cases also compare the boolean predicate with pathlib;
real capture controls reject artifact, configuration and toolchain symlinks that
escape their physical roots.

Performance evidence belongs to matched installed baseline/candidate Mathlib
checks, with unchanged captured inputs, report JSON and Lean helper bytes. The
historical profiling timings are context, not a causal comparison for this change.
The containment substitution reduces lexical CPU/allocation work; it deliberately
does not reduce filesystem resolution or metadata validation calls.
