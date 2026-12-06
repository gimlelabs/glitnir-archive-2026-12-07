# Reference report staging

The paired reporter needs independent regular copies of the reference and
candidate own-module files beside their complete frozen dependencies. Lean picks
one search root for a package, so splitting a package across roots can hide a
nested import.

The reference root uses `report_staging.reference_tree`: outside the own module's
ancestor branch, a directory link presents a complete frozen dependency subtree.
Own ancestors remain real directories, created before any aliases. Own `.olean`,
`.olean.server` and `.olean.private` files are still separately copied with the
existing bounded no-follow input reader and exclusive destination creation.

The candidate root retains its full per-file link layout. Only its closure feeds
`replay.module_files` and the replay identity; their exact leaf-to-snapshot-to-CAS
checks are unchanged. The reporter still loads its shared dependency data from
the snapshot and separately finalizes each own module. The separate kernel replay
remains the proof authority, and no Lean helper bytes or persisted formats change.

Before aliases are created, an iterative no-follow directory inventory requires
every leaf to be a recorded artifact link with its exact captured CAS target.
Unrecorded data, missing leaves, foreign directory links and retargeted recorded
links fail closed. Empty package namespaces are omitted, preserving the previous
root-selection behavior; nested empty directories within an aliased nonempty
package can be visible. The snapshot is private and immutable under the existing
whole-check artifact-store lease.

Own ancestors are recorded by device/inode and rechecked before population.
Exclusive alias creation rejects case-insensitive or normalization collisions,
rather than letting an own-file copy follow an alias into frozen data. The normal
outer scratch context owns every alias for the complete check; its cleanup unlinks
directory links without following or chmodding their targets, including on failure.

The check's cancellation event and deadline are polled through inventory and
staging. Existing snapshot traversal/file ceilings bound remembered metadata. The
candidate's tree and all fresh input hashing retain their existing behavior.

Regression tests cover ancestor overlaps, companion files, flat/empty trees,
physical name collisions, malformed links, mid-staging Stop and partial cleanup.
Native tests run the actual checking pipeline and compare the complete paired
report against a second invocation using the previous full reference layout for
`Example`, `Example.Note` and `Example.Deep.Note`. Only ephemeral reference closure
locations are normalized.

The matched [Linux pilot](https://github.com/gimlelabs/glitnir/actions/runs/47709916792)
compared installed `9ed506d` and `8792a30` in four fixed baseline/candidate trials.
Reference-root creation fell from 1.64/1.59 s to 0.96/0.99 s (38–41%); scratch
cleanup fell from 1.34/1.30 s to 0.93/0.92 s (29–31%). The candidate's full tree
remained essentially unchanged. This is roughly one second of targeted work
saved on this fixture. Whole-check times were 74.14/70.24 s versus 69.54/69.94 s:
only two runs per version, with warming and a small/noisy overall effect.

Peak Python-worker RSS increased about 7–8 MiB for the bounded inventory metadata.
This does not measure Lean process-tree memory or establish two-worker capacity.
All five checks passed 7/7 with identical complete reports, actual input identities,
helper bytes and settings; warm CAS leases added no bytes. All 15 actual-byte
comparisons matched and retained Unverified Lake provenance. The rebase preserves
the qualified source tree; later documentation records this evidence only.
