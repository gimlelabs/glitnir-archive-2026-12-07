# Pinned public Mathlib workloads

The default seven-theorem notebook exercises `ring`, `linarith`, `norm_num`,
`aesop`, `ext`/`simp`, `positivity` and induction while importing full Mathlib.
`MathlibProofHeavy.lean` is a bounded proof-heavier control: twelve repetitions of
one three-variable degree-six polynomial identity, each expanded into 28 terms
and proved with `ring`. It adds repeated tactic/own-proof work, not diverse hard
mathematics. The prototype compiles; qualification measures its actual stage costs.
The manifest pins every public package. `lean-toolchain` is derived from each
installed backend and both runtimes must support the same version.

The manual `mathlib-benchmark` job in `check.yml` takes full same-repository
baseline/candidate SHAs. Ordinary PR/push checks skip it. A benchmark dispatch
skips duplicate ordinary jobs because it builds both wheels itself. Inputs pass
through quoted environment variables and are validated before Git commands;
permissions stay read-only and public candidate creation remains push/main-only.

The driver verifies installed wheels against their pinned sources, prepares both
notebooks, then performs a genuine cold baseline check into fresh private normal
CAS/replay storage. No CAS/replay metadata is restored across jobs. Four fixed warm
trials follow: baseline, candidate, baseline, candidate. All checks retain normal
sandboxing, fresh byte hashing and fresh own-module kernel replay. Every expected
theorem name/status, complete normalized report, actual input identity, replay mode
and resource setting must match. Warm leases use identical blob sets and add no
bytes. Prepared notebooks/manifests remain byte-identical to the committed fixture.
Each saved map is bound to the check's recorded identity before three actual-byte
comparisons. Matching bytes never upgrade Lake provenance from **Unverified**.

All helper bytes must match by default. Explicit `allow_reader_change` permits
only `ProjectRead.lean` to differ across versions, bound to pre-run verified source.
Reporter/replay bytes still match, and each runtime's repeated helper bytes remain
identical. This exception is recorded in the results.

## Two-worker qualification

Run the driver's `--qualify-workers` flag on a Linux host with at least 28 GiB
physical RAM, four CPUs and 35 GiB free disk; a 32 GiB host is the recommended
rehearsal size. It needs Git, uv, the Lean launcher and a working mandatory Linux
sandbox, as prepared by the ordinary CI job. For example, from a full checkout:

```sh
python3 backend/scripts/benchmark_mathlib.py \
  --root /tmp/glitnir-worker-qualification \
  --baseline BASELINE_FULL_SHA --candidate CANDIDATE_FULL_SHA \
  --allow-reader-change --qualify-workers
```

Use full same-repository commits and a fresh empty private root. Permit the reader
exception only when comparing that deliberate helper change. Host capacity is
checked before wheel builds or cold replay. The standard hosted CI job runs the
ordinary comparison; its 16 GB runner does not offer a two-worker option.
Run on a VM or bare-metal host without a narrower container/cgroup allowance;
this driver measures host resources and does not infer container limits.

After the ordinary result is saved, the candidate runs two
sequential controls followed by two concurrent proof-heavier checks. Each worker
gets its own actual `tempfile` root, Lean slot, scratch, manifests, receipts and
outputs. Workers share the same prepared project and normal cooperating CAS/replay
caches, with existing leases, immutable blobs and atomic record publication.
This is a checker experiment on one host, not Taskvalet agent/deployment testing.

Both modes use the same explicit per-worker settings: two Lean threads and
`min(16384, floor((physical MiB - 4096) / 2))` for Lean's allocation budget. The
experiment refuses fewer than four CPUs or a budget below 12288 MiB per worker;
it never clamps an insufficient budget upward. `-M`/`-j` are Lean controls, not OS
RSS or CPU quotas. Global capacity guards still apply while both workers run.
This minimum is a conservative qualification policy, not a capacity guarantee.

[Run 47719576510](https://github.com/gimlelabs/glitnir/actions/runs/47719576510)
completed its ordinary full-Mathlib comparison, then failed the first heavier
sequential reader at its 5943 MiB Lean limit on a 16 GB host. No concurrent check
ran. The failed control's leader was reaped with no live or unresolved observed
descendants. Its result is a failed qualification, not evidence that two workers
fit. The early capacity check preserves that evidence and avoids repeating the
long cold replay on a host known to be too small for this budget policy.

A successful qualification requires all twelve named theorems from each check,
identical complete reports/maps/source/helper bytes and cache work, matching
actual bytes, reaped workers, no live or unresolved observed descendants and no leftover scratch
directories. Scratch acceptance uses the parent command receipt's
`post_reap_scratch` inventory, collected after command-group cleanup and leader
reaping, including on failure. The worker's `pre_exit_scratch_directories` is
only diagnostic: the mandatory sandbox's process-lifetime seccomp directory is
normally removed at Python exit. The parent never sweeps leftovers to pass;
missing, unreadable, linked or changed temp roots and surviving directories fail
closed. The parent holds a no-follow directory descriptor from before launch until after
inventory, so replacing a phase root with an empty directory cannot hide leftovers.
Each receipt names the same phase temp root supplied to its worker.
Both process lifetimes and actual check intervals must overlap, with
two live Lean processes observed together. Any worker failure or interruption sets
a shared stop signal before the executor waits for peers. Partial receipts are
retained and qualification stays failed/nonzero. The completed ordinary comparison
remains a separate result, not a substitute for successful worker qualification.

Compare external batch makespan using the same launch-through-reaping boundary
for sequential/concurrent controls; per-check latency and start/end offsets are
also retained. Results cover this shared-project fixture and chosen budgets.
This is one ordered batch pair, so warming and time trends can affect the ratio.

## Resource and timing interpretation

Linux `/proc` sampling follows only owned ancestry, retaining PID/birth identities
when observed children reparent. It sums own `utime+stime`, not child counters;
CPU is an observed lower bound. RSS sums double-count shared pages, and sampled
maxima miss unsampled peaks. No command lines or environment data are read or
uploaded. Sampling grants no termination authority and retains bounded aggregates.
A real-kernel CPU/allocation regression checks the parser on Linux CI.
`observed_lean_cpu_s` is the Lean subset; `observed_cpu_s` also includes Python
and wrappers. Sampling contributes to measured wall and Python CPU time, with
additional collectors in concurrent mode. These instrumented results cannot
establish an uninstrumented production speedup or an exhaustive orphan guarantee.

Reader diagnostics split pre-header, header/import setup (including plugins and
initializers), commands and module writing. Reader wall minus native `main` is an
outside-main residual: bootstrap plus report serialization/write, exit and monitor
overhead. It is not pure compilation time. Compare total wall/CPU as well because
work may move between bootstrap and header loading.

`self_max_rss_bytes` is Python-worker RSS. `max_waited_child_rss_bytes` and native
`waited_child_cpu_s`/`waited_child_major_faults` can describe sandbox wrappers;
they do not measure Lean itself. Use the explicitly sampled process-tree fields
with their limitations. Capacity minima include successful samples; a gate error
includes its breaching value.

## Bounds and artifacts

Preparation and commands share a 90-minute budget under a 120-minute job ceiling.
Initial preparation requires 35 GiB free disk and 12 GiB RAM. Commands stop below
the 10 GiB disk floor or 512 MiB available memory. Logs are capped at 16 MiB per
command. Cleanup terminates owned command groups even if leaders already exited.
Unused SDK removal is restricted to the ephemeral GitHub-hosted VM. Actual host
capacity is recorded; [standard public runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-github-hosted-runners-for-public-repositories)
have finite guarantees, so a failed capacity gate is a failed qualification.

Artifacts contain source/settings bindings, normalized reports, actual-byte
outcomes, bounded aggregate metrics and cleanup receipts. Private caches, raw maps,
raw logs and credentials are excluded. All trial timings are retained; cold replay
is separate and OS caches are not flushed. Results are workload/runner observations,
not general latency, memory or multi-host scaling guarantees.
