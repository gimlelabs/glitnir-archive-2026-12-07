# Reader startup and header loading

`ProjectRead.lean` imports `Lean.Elab.Frontend` rather than the umbrella `Lean`
module. This provides the frontend APIs it actually uses without importing the
rest of Lean merely to compile the trusted reader. The project's own header still
goes through the same `processHeaderCore`, with identical module setup, options,
artifact paths, plugins and initializer behavior. No project imports are omitted
or reused across processes. The reporter and independent kernel replay are unchanged.

The reader's private source report includes monotonic nanosecond diagnostics:

- `before_header`: entry to the header-processing boundary, including setup and parsing.
- `header`: initializer/dynamic-library setup and `processHeaderCore`.
- `commands`: command parsing/elaboration and optional continuation-boundary checks.
- `write`: emitting the reference module.
- `main`: the sum of those four intervals, ending after module emission.

These are untrusted diagnostic durations. The parent ignores them when validating
source declarations or deciding proof statuses. They are not persisted proof data,
not cache keys, and not a public result schema. The difference between the parent
reader span and `main` also includes the final JSON write, process exit and polling;
it must not be presented as an exact measure of helper compilation alone.

The native oracle compares the current reader to the broad-import program pinned
at commit `de2af9fff475135f25c1a3c8fa455a3803c84732`. It requires identical declaration
and failure reports (excluding diagnostic timing), plus byte-identical emitted
`.olean` companions, for ordinary/scoped/polymorphic declarations, examples,
module visibility, explicit Lean imports and refused commands. The public source
commit is an ancestor available in the live test job's full checkout.

Changing the reader bytes changes the existing checker/helper identity, so earlier
saved checks cannot silently become current under the new helper. This does not
introduce a compiled-helper cache or persistent Lean worker. Full-Mathlib measured
qualification is required before claiming a startup or overall latency improvement.
