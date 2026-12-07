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
introduce a compiled-helper cache or persistent Lean worker.

## Matched Linux observation

[Run 47712982532](https://github.com/gimlelabs/glitnir/actions/runs/47712982532)
compared `8792a30cf3483b27fa5fdaffd593f77777f30ac1` with
`e9c11c290de9acf0672f14f4ba4ba9992581ea38` on the pinned public Mathlib fixture.
Reader wall times in A/B/A/B order were 8.359 / 7.294 / 8.070 / 7.287 seconds:
0.78–1.06 seconds less in these two matched pairs. Total check times were
95.591 / 91.913 / 91.538 / 91.071 seconds, so the overall change remains small
and sensitive to warming and runner variation. Python CPU was essentially flat.

All five checks, including the baseline cold replay, passed all seven theorems
with identical complete normalized reports. All fifteen actual-input comparisons
matched while retaining Unverified Lake provenance. The warm checks used the
same input map, resource settings and CAS contents, adding no blobs. Reporter and
replay helper bytes were unchanged; each executed reader matched its pinned
installed source. Python peak RSS showed no material regression. Wrapper child
CPU/RSS are not measurements of Lean's process tree.

The candidate's two `main` measurements were 4.463 / 4.397 seconds, including
4.121 / 4.051 seconds in header setup. Wall time outside `main` was
2.832 / 2.890 seconds. Baseline phase timings are unavailable, so these numbers
do not establish which phase caused the improvement. Two warm observations per
runtime do not establish a general latency guarantee or a candidate cold-start gain.
