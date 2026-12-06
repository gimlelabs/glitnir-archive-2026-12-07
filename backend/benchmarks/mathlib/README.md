# Pinned public Mathlib workload

This seven-theorem notebook exercises `ring`, `linarith`, `norm_num`, `aesop`,
`ext`/`simp`, `positivity` and induction while importing full Mathlib. The manifest
pins every public package. The driver derives `lean-toolchain` from the installed
backend's one supported toolchain and requires baseline/candidate versions to agree.

The opt-in `mathlib-benchmark` job of `check.yml` accepts full same-repository
baseline/candidate SHAs through `workflow_dispatch`. Ordinary PR/push checks do
not run it. A benchmark dispatch skips duplicate ordinary CI jobs, since it builds
both pinned wheels itself. Workflow inputs are passed through quoted environment variables and
validated before Git commands. Existing check/release permissions are unchanged.

The job builds and verifies two installed wheels, prepares this fixture, and runs
a real cold baseline check into a new private cache. No CAS or replay metadata is
restored from another job. Four fixed warm trials follow: baseline, candidate,
baseline, candidate. All checks retain normal sandboxing, byte hashing and fresh
own-module kernel replay; they must check all seven theorems. Complete normalized
reports, actual input identities, helper bytes and replay modes must agree. Each
comparison defaults to exact equality for all three helpers. The explicit
`allow_reader_change` input permits only `ProjectRead.lean` to differ across
revisions, bound to each runtime's pre-run verified installed source. Reporter
and replay bytes must still agree, and repeated trials of each runtime must use
identical helper bytes. This allowance is recorded in the results.

Each
warm artifact lease must use the same blob set and add no data. Prepared source
and Lake manifests must remain byte-identical to this committed fixture. Each
run's captured map is compared against actual files three times afterward, without
upgrading unknown Lake provenance.

Preparation and commands have a shared 90-minute budget under a 120-minute job
ceiling. A 10 GiB disk floor is monitored throughout commands. Initial preparation
requires 35 GiB free disk and 12 GiB RAM; commands stop below 512 MiB available
memory. Each command's log is capped at 16 MiB, and cleanup terminates its owned
process group even if its leader already exited. Unused SDKs are removed only from the
ephemeral GitHub-hosted benchmark VM; the actual capacity is recorded. Public
[standard hosted runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-github-hosted-runners-for-public-repositories)
have finite resource guarantees, so a failed capacity gate is a qualification
failure, never a reason to lower the guard.

Artifacts contain result/settings/source bindings, normalized report JSON and
byte-comparison outcomes. The private cache, raw input maps, scratch and credentials
are not uploaded. All trial timings are retained; cold replay is reported separately.
Results describe this workload/host, not a general performance guarantee.

Readers that emit private native timing fields also report header/import setup,
command work and module writing. Header time includes plugin/initializer work.
Reader wall time minus the native `main` interval is an outside-main residual:
startup/compilation plus final report serialization/write, exit and supervision.
It is not an exact bootstrap measurement. Compare reader wall and checker Python
CPU as well, since
a narrower bootstrap import may move work into project header loading.

`self_max_rss_bytes` is Python worker RSS; `max_waited_child_rss_bytes` is the
largest waited child during the whole check. On Linux, sandbox wrappers mean this
RSS and each native span's `waited_child_cpu_s`/`waited_child_major_faults` do not
measure Lean itself. They cannot establish reader memory, native CPU or a
simultaneous process-tree total. Command capacity minima cover successful samples;
if a capacity gate trips, the error includes its breaching value. Safe command
receipts and failure metrics are uploaded alongside results, excluding raw logs.
