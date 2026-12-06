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
locations are normalized. A matched full-Mathlib comparison remains required
before this optimization is qualified; link-count savings alone are not latency
or memory evidence.
