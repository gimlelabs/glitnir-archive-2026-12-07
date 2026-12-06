# Developing Glitnir

This guide is for contributors and maintainers. To install and use Glitnir, see
the [README](README.md). Pull requests are limited to invited collaborators; see
[CONTRIBUTING.md](CONTRIBUTING.md). [AGENTS.md](AGENTS.md) holds the repository's
invariants, the interface names to review before any rename, and the release
steps; [docs/1.x-compatibility.md](docs/1.x-compatibility.md) decides what 1.x
keeps stable.

## Repository layout

The repository has three parts:

- [`backend/`](backend/README.md): the Python backend, including the notebook
  renderer and the checking services.
- `extension/`: the VS Code extension, with its source, webview assets,
  build scripts and tests.
- [`skills/`](skills/glitnir-notebooks/SKILL.md): the authoring skill for coding
  agents.

## Architecture

- **One renderer.** The backend's `glitnir/preview/app` is the canonical
  renderer. `npm run compile` exports it from the Python in
  `GLITNIR_BUILD_PYTHON` (`python -m glitnir.preview.editor --export`) into
  `dist/media`, with `dist/editor-runtime.json` recording its identity. At
  runtime the extension's probe refuses a backend whose renderer differs ("The
  installed Glitnir runtime is incompatible with this Glitnir build"), so build
  the extension against the wheel of the same commit. Do not maintain a second
  renderer. The workbench is five scripts, `workbench.js`, `figures.js`,
  `reading.js`, `inspector.js` and `chrome.js`, loaded in that order after
  `export.js`, `circuits.js` and `cards.js`; they share their names through
  `window.glitnirWorkbench`, which is the workbench's own namespace and no
  interface. `index.html`'s tags are the one list of scripts: the webview
  rewrites every tag and inserts its own at `<!-- host scripts -->`, the
  renderer tests load what the page lists, and a gallery must do the same
  rather than name the files.
- **Thin, universal VSIX.** The packaged extension contains no Python, Lean or
  Mathlib. Packaging pins the backend wheel in `backend/dist` (asset name, size,
  SHA-256 and release tag) as `glitnirBackend` in the packaged `package.json`;
  **Set Up Environment** downloads and verifies exactly that wheel.
- **Layers.** The backend has six layers: `glitnir.providers`, `glitnir.lean`,
  `glitnir.execution`, `glitnir.notebook`, `glitnir.preview` and `glitnir.service`.
  A module imports only from its own layer or below, and
  `backend/tests/test_layering.py` enforces it. `glitnir.preview` holds the
  renderer's view-model and assets and starts no thread or server, but it is
  not side-effect free: the editor's `--export` command writes the renderer
  bundle, and snapshot fingerprints may run git.
  `glitnir.service.preview` composes two components, `runs.DirectiveRuns`
  (evidence and decision runs, remembered Lean output, saved failures) and
  `views.ViewDrawing` (view jobs and saved drawings), which share its locks and
  cancel event through a frozen `PreviewContext` and never hold the service.
  `glitnir.notebook.records_schema` says what a well-formed
  `<Notebook>.glitnir.json` is; `check_records` reads, writes and interprets
  one. `notebook.proof_observations` validates and atomically replaces one
  bounded, display-only `<Notebook>.glitnir-observations.json` sidecar, separate
  from check, evidence, decision and view records. `service.cli` exposes a
  versioned `observation` report with source-validated goals and a sampled
  freshness label. It does not change project files or start a proof recording
  or independent check; comparison can use private scratch and artifact cache.
  `glitnir.lean.project_checking` holds the two checks, `check_project` and
  `check_candidate`, and the orchestration between their Lean runs; the runs
  themselves (`observer`), where a run failed (`failures`), examples checked
  as theorems (`examples`), what the report and replay programs said
  (`reports`, `replay`) and a decision block's text and verdict (`candidate`)
  are its own modules.
  Each dictionary that crosses a layer is a declared `TypedDict`, defined where
  it is produced: the checker's result in `lean/results.py`, validated
  provider output in `providers/outcomes.py`, the records file in
  `notebook/records_schema.py` (whose validators are pinned to the shapes by
  `tests/test_records_schema.py`), the directives in `notebook/directives.py`,
  and what the renderer receives in `preview/snapshot.py` and
  `preview/cards.py`. The helper programs' JSON in
  `glitnir.lean` before its validators, provider output before its validator
  and request bodies stay `dict[str, Any]`.
- **Providers.** Optional features come from packages registered under the
  `glitnir.providers` entry-point group, against the interfaces in
  `backend/src/glitnir/providers/__init__.py`, with their output validated by
  `glitnir/providers/outcomes.py`. The core backend has no runtime
  dependencies; the Forseti provider is maintained and distributed privately.
- **Proof authority.** Only the backend's sandboxed project check, with its
  independent kernel replay, decides a status. The user guide's
  [Checking](docs/guide.md#checking) and [Imports and caches](docs/guide.md#imports-and-caches)
  sections describe the behavior users see; AGENTS.md states the invariants
  that the replay cache and incremental replay must keep, and
  `ProjectReplay.lean` documents the argument.
- **Paired reporting.** One toolchain-compiled reporter shares the frozen raw
  dependency import state, then independently finalizes each isolated own module.
  The separate kernel replay remains the authority. See
  [paired Lean reporting](docs/lean-reporting.md) for the import guards, region
  lifetime, output limits and performance evidence.
  [Reference report staging](docs/reference-report-staging.md) describes the
  sparse reference namespace and the unchanged candidate provenance layout.
  [Reader startup](docs/reader-startup.md) describes the frontend import boundary,
  private native timing fields and pinned-baseline oracle.
  The [remaining Mathlib bottlenecks](docs/mathlib-check-bottlenecks.md) profile
  prioritizes path/staging work and separates it from reader import loading.
  [Lexical path calculations](docs/lexical-paths.md) describes the POSIX fast
  path and the filesystem/provenance checks it leaves in place.
- **Replay inventory.** Prepared inspection asks Lake for the full private import
  closure needed by reporting and kernel replay, including non-exported imports.
  It preserves the saved source's module flag and visibility. Fingerprint v5
  invalidates earlier saved results whose inventories could omit these inputs.
- **Named proposition display.** A project check may record one head-definition
  expansion for a named proposition, or the constructor signature of a
  single-constructor proposition. The card labels it display only and states
  its one-step/4096-character bound. Display work has separate heartbeat and
  depth limits; failure leaves the proof status intact. The expansion follows
  the saved claim's source/environment freshness. Older records have none;
  check the notebook again to populate it.
- **Saved results.** Fingerprint v6 binds the actual input map recorded by the
  explicit check (`lean/checked_inputs.py`), in `<Notebook>.glitnir-inputs.json`.
  Readers compare captured artifact/toolchain/source/configuration contents and
  inventory membership without invoking Lean, Lake or project code. Descriptor
  traversal refuses symbolic links/nonregular files, enforces resource limits,
  and rechecks mutations. Within one comparison, a bounded parent-descriptor
  LRU avoids repeated ancestor walks while retaining final binding checks. A
  bounded process-local LRU reuses a digest only while
  its inode, device, size, mode, mtime, ctime and link count still match. No stat
  signature or absolute path enters a portable identity.
  Missing, foreign, malformed, raced or unsupported provenance is unverified.
  Lake preparation is always unverified: matching compiled files does not prove
  their source/build inputs are current. In particular, reading `include_str`
  data after compilation cannot attest what the artifact embedded. Definite
  captured-file changes are stale even when build provenance is unsupported.
  Toolchain-only checks can be current under the trusted installed-toolchain
  boundary. Older v5 records remain historical and readable; check again to
  record an input map. Per-claim source-prefix binding and independent kernel
  replay remain; supported toolchain-only currentness additionally binds the whole
  saved file. A partial recheck does not grant its new map to carried claims.

  Cooperating backend writers serialize each notebook's records read/modify/write
  through `notebook.records_lock.records_transaction`. The hidden
  `.<Notebook>.glitnir.json.lock` file stays beside the records: never remove it
  while writers may be active. A fresh descriptor per transaction uses `flock`
  on supported local filesystems. Acquisition waits at most five seconds and
  honors Stop/close; Lean and provider execution never hold it. Source and
  cancellation are rechecked after acquisition. Lock entry and save failures
  follow each writer's existing error handling. Readers remain lock-free;
  input maps and records are still separate atomic replacements, so readers
  must fail closed on mixed generations. This coordinates cooperating same-user
  writers; it does not prevent a user replacing the lock during a transaction.

  Capture and input-map readers share a ceiling of 150,000 file records. A
  measured full-Mathlib notebook with additional packages requires about 115,000
  records after including the trusted toolchain and source inventories. Input
  maps have a separate 64 MiB limit. The 32 GiB
  snapshot byte budget, 500,000 traversal-entry budget, deadlines, cancellation
  and independent replay checks still apply; Lake build provenance remains
  unverified even when captured bytes match.

  Snapshot capture also reuses input-parent descriptors within one capture:
  at most 32 retained handles, with a separate bounded directory-identity map.
  Every component is opened without following links; eviction/reopening checks
  the remembered identity. Before returning a snapshot, capture rechecks live
  bindings from children to ancestors, so a moved or replaced parent cannot
  hide behind an open handle. All handles close on success, error or Stop.
  File contents are still read and hashed for every capture; this caches only
  directory handles and does not change the snapshot identity or proof checks.

The [freshness regressions](docs/freshness-reproductions.md) exercise transitive
artifact changes, unsupported embedded-input provenance and swapped artifacts
using real Lean checks and preview status. Run `backend/scripts/measure_freshness.py
PATH/Notebook.lean` in a fresh installed-wheel process to report first-open and
repeated-open timings, actual hashed bytes, peak RSS and verification status.
The first process open may benefit from the OS file cache; it is not a cold-disk
benchmark. Repeat comparisons still walk/stat the inventory.
Live HTTP reads use the service-owned background fingerprint worker; pending
reads collect needed imports without fingerprint I/O, then completed frozen
memos are delivered once within a short rejection deadline. See
[background verification](docs/background-freshness.md) for scheduling, currency
and measurement details. Synchronous CLI and action validation are unchanged.
The
[1.x compatibility contract](docs/1.x-compatibility.md) separates stable
core promises from experimental integrations and lists the remaining release
evidence.

## Build and test

With Python 3.12+, uv and Node 22+, run from the repository root:

```sh
uv build backend --wheel --out-dir backend/dist
uv venv --python 3.12 --no-python-downloads .venv
version=$(node -p 'require("./package.json").version')
wheel="backend/dist/glitnir-${version}-py3-none-any.whl"
test -f "$wheel"
uv pip install --python .venv/bin/python -c backend/requirements-dev.lock \
  "${wheel}[dev]"
(cd backend && ../.venv/bin/python -m pytest \
  && ../.venv/bin/black --check src tests scripts \
  && ../.venv/bin/isort --check-only src tests scripts \
  && ../.venv/bin/flake8 src tests scripts && ../.venv/bin/mypy src scripts)

npm ci
export GLITNIR_BUILD_PYTHON="$PWD/.venv/bin/python"
npm test
npm run package
```

`npm run package` expects exactly one backend wheel in `backend/dist`. Move
older ignored wheels aside before packaging a new version locally. CI downloads
only the wheel built for its source revision.

Backend tests import the installed wheel, so rebuild and reinstall it after
changing `backend/src`. `pytest -m "not live"` leaves out the live Lean tests
(see [Live Lean tests](#live-lean-tests)).

Native checking consumers can opt into `check_project(include_error_detail=True)`.
When a later compiler failure leaves a successfully checked prefix, the result
includes `first_lean_error`: a line, column and at most 1024 characters of compiler
context. This is diagnostic only and never changes claim status. First-command
and unavailable failures retain their existing message contract. Subprocess file
output limits also retain any tighter soft or hard limit inherited from the host.

`GLITNIR_BUILD_PYTHON` is the Python whose installed backend `npm test`,
`npm run compile` and `npm run package` export the renderer from (default
`python3`). Point it at an environment holding the wheel built from the same
commit.

### Packaging the VSIX

`npm run package` builds the universal thin `glitnir-VERSION.vsix` in the
repository root. It needs exactly one backend wheel in `backend/dist`, which it
pins, and then verifies the package: no managed runtime or native binaries, the
size limits, the version and the backend binding. `GLITNIR_PACKAGE_VERSION`
overrides the package version and `GLITNIR_BACKEND_RELEASE_TAG` (such as
`v0.1.1`) records the release the backend is downloaded from; CI sets the tag
from `package.json`.

`.vscodeignore` lists what the VSIX includes: `README.md` (the Marketplace page),
`LICENSE`, `THIRD_PARTY_NOTICES.md`, `CONTRIBUTING.md`, `SECURITY.md`, `dist/`,
the authoring skill and a few runtime dependencies. This file is not packaged.
The README must not contain SVG images other than trusted badges, which `vsce`
rejects, and its links to repository files are absolute GitHub URLs so they
work on the Marketplace.

### Host test

`npm run test:host` runs the extension in a separate VS Code profile and never
touches your own settings. It uses `GLITNIR_TEST_PYTHON` (or
`GLITNIR_BUILD_PYTHON`) as the installed backend. Set `GLITNIR_TEST_VSIX` to a
packaged VSIX to test that installation instead of the source tree, and
`VSCODE_EXECUTABLE_PATH` to use an installed VS Code rather than downloading one.
On Linux, run it under `xvfb-run -a`. If your shell sets `ELECTRON_RUN_AS_NODE`
(some editor-integrated terminals do), unset it first. CI also checks a fresh
setup from the packaged VSIX with `extension/scripts/check-thin-install.cjs`.

Run `npm test`, `npm run package` and `npm run test:host` when host behavior
changes. Run the backend's complete pytest, black, isort, flake8 and mypy checks
when changing Python or its packaging. The private provider repository runs
its own checks.

## Live Lean tests

The backend's `test_live_` tests run Lean. The backend's conftest marks them
`live`, and a test that uses the `project_toolchain` fixture must have that
name. They skip locally unless `GLITNIR_REQUIRE_PROJECT_INSPECTION=1` and
`GLITNIR_TEST_PROOF_TRACE=1` are set with Lean 4.36.0 (the one version Glitnir
checks, `project_inspection.TOOLCHAIN`) and a working sandbox; with both set, a
live test that skips fails instead.

```sh
cd backend
GLITNIR_REQUIRE_PROJECT_INSPECTION=1 GLITNIR_TEST_PROOF_TRACE=1 \
  ../.venv/bin/python -m pytest -m live -rs
```

Replay-cache tests that only need a recorded base start from a per-test copy of
one recorded once per session (`recorded_replay_cache`); tests of the cold path
use `fresh_replay_cache`.

Each project check a backend live test runs through
`project_checking.check_project` or `check_candidate` (looked up when called,
so not those made through the editor service or the compute worker), writes a
`check stages <test> <file>: resolve 4.2 s, capture …` line after the test's
outcome, so CI logs show where each check's time goes.
The stages are those of the result's `stage_ms` (see
`project_checking.StageTimes`), which is never saved in `.glitnir.json`.

Glitnir runs its Lean helper programs (`backend/src/glitnir/lean/*.lean`) with
`lean --run` and reads JSON from their output, so they must elaborate on the
supported Lean with no messages at all; a deprecation warning breaks a check.
`backend/scripts/check_helpers.py` composes each one as a check does, from the
installed backend, and elaborates it with the installed toolchain, failing on any
output. Run it after changing a helper or `TOOLCHAIN`:

```sh
.venv/bin/python backend/scripts/check_helpers.py
```

Two helpers mirror Lean 4.36.0 structures with `unsafeCast`:
`ProjectReplay.lean`'s `KernelFields` (`Kernel.Environment`, through which
`rebuild` places the replayed imports in an empty environment) and
`ProjectReport.lean`'s `ExportedAxioms`. When changing `TOOLCHAIN`, compare
each with the new Lean's source field by field. `rebuild` refuses to run on any
other Lean version and checks the mirror against the public accessors before
using it, so a stale mirror fails the check rather than building anything.

## Continuous integration

CI (`.github/workflows/check.yml`) runs on Linux only; verify macOS locally. Its
jobs are:

- **build** builds the backend wheel once per run, so a retry tests
  the same bytes.
- **extension** installs the backend wheel, runs the backend's tests with
  `-m "not live"` and its linters, `npm test`,
  the minimal runtime bridge test, `npm run package`, a fresh setup from the
  packaged VSIX and the isolated host test.
- **live** runs the backend's `-m live` tests against the supported Lean
  (`TOOLCHAIN`, 4.36.0) in the bubblewrap sandbox, where a skipped live test
  fails.
- **helpers** elaborates every Lean helper program on that Lean with
  `backend/scripts/check_helpers.py`, requiring no output.
- **candidate** creates a release candidate from a `main` push when the
  extension, live and helpers jobs pass and the
  `RELEASE_CANDIDATES` repository variable is `true`
  (`.github/workflows/candidate.yml`).

Keep public CI independent of private repositories. Tests requiring an external
corpus or optional simulation must declare those prerequisites without skipping
independent tests in the same module.

## Releases

Release instructions for maintainers are in [AGENTS.md](AGENTS.md#releases),
including [Marketplace publication](AGENTS.md#marketplace-publication): publishing
a GitHub release publishes its exact VSIX after verification and the owner's
approval. Package versions are explicit in `package.json` and `package-lock.json`;
the private Forseti provider has its own version and release process.

Keep version-specific release notes in `docs/releases/vVERSION.md`. Candidate
uploads generate installation and validation instructions; the publication
handoff must also link the reviewed version-specific notes at the candidate's
source commit. Leave draft notes untouched while upload retries are possible.

The Marketplace icon `extension/icon/glitnir-128.png` is rendered from
`extension/icon/glitnir-icon.svg` by `extension/icon/render-icon.sh` (needs
`rsvg-convert`); commit both after a change.

## Extension packages

Glitnir finds provider packages through the `glitnir.providers` entry-point
group and installs them with **Glitnir: Install Extension Package…**. Before
installing, it reads the wheel's metadata without running it and refuses:

- a file that declares no `glitnir.providers` entry point, or is the backend
  itself;
- a wheel that could reach beyond its package: one that touches the backend's
  own files, adds a startup hook (`.pth`, `sitecustomize`), names a command like
  a path or after another package's command, or needs an extra it does not
  offer;
- an `entry_points.txt` that is not plain `[group]` headers and
  `name = module:attribute` lines, without comments or indentation;
- file names or a file list (RECORD) that are not plain ASCII, a file list that
  does not give each file's SHA-256 hash and size, or an archive that is not a
  plain zip (ZIP64 records, an archive comment).

uv installs a copy that Glitnir writes from exactly the files it checked. Only
extras whose packages Glitnir knows to be published on PyPI are offered (for now
`z3-solver`).

The package picker offers an authorized user a local wheel for Forseti. Public
releases carry only the Glitnir VSIX and backend wheel; they do not pin or
publish a private provider. Historical releases that pinned a provider remain
verifiable by `release-candidate.cjs` and `release-assets.ts`.
`extension/scripts/providers.py packages` reports each provider's installed
extras (those whose requirements are all installed), which the upgrade carries
over, filtered through the registry's extras. **Install uv** runs Homebrew or the
official installer of `UV_VERSION` in `extension/src/backend-install.ts`, in a
terminal created with an explicit environment and `strictEnv: true` (the host
test checks that neither the editor's environment nor `terminal.integrated.env`
reaches it); bump it, and the version shown in the README
and `extension/media/setup.md`, to a uv release at least two weeks old.

## Static export (galleries)

A gallery can publish notebooks from their committed `<Notebook>.glitnir.json`
without running any checks. This gallery API is experimental in 1.x (see
[docs/1.x-compatibility.md](docs/1.x-compatibility.md)): a gallery pins a core
range no wider than one minor release. `glitnir.service.static_export.SavedNotebook`
reads a saved notebook and its saved results for the canonical renderer:

- `snapshot(run_prompts=False)` returns the snapshot the renderer reads from
  `GET /api/notebook`. Each saved result is compared only with the saved source:
  one whose source changed since its check is out of date, and every other one
  is shown as recorded. It is never compared with the reader's Lean environment,
  so the snapshot sets `preview.recorded` and the renderer shows "Saved results,
  shown as recorded", never "current". By default, evidence and decision cards
  show their saved results without what running them would need, such as an
  extra to install; `run_prompts=True` keeps those prompts. A result saved
  without a known environment fingerprint is never shown as recorded, and
  `preview.project` gives the project's root relative to the notebook, so the
  snapshot holds no local absolute path. Saved failed evidence and decision
  runs are shown as recorded too: a card whose last run failed for this source
  says so ("Failed, as recorded", or a note above its chart or outcome), and a
  failure recorded for other source is not shown.
- `asset(path, sha256)` returns an image the prose shows.
- `view_imports()` lists the modules to build before drawing views.
- `draw_view(cell, line)` returns the view's saved drawing from the `views`
  section of `<Notebook>.glitnir.json` as recorded, without running Lean, when
  the source through its directive and the provider match. Otherwise it draws
  the view and waits for it, as the editor does: with Lean in the sandbox, from
  the project's own build, with the notebook's proofs skipped. That drawing is
  not saved; static export never writes records. Drawing checks nothing.
  Committing the `.glitnir.json` keeps a gallery Lean-free for views.

The module's `export_styles()` returns the CSS that **Export HTML** embeds
(`GET /api/export/styles`). `sibling_exports(directory, snapshot["references"])`
returns the referenced modules whose regular `Module.html` files already exist
beside the page being built. Pass that list to the renderer as the available
exports so notebook and imported-claim links work without emitting dead links.
For a clean multi-page gallery, use two passes: write every page without sibling
links first, then regenerate every final page after all expected HTML files are
present. Publish only the final pass. This makes links in both directions
independent of generation order while still verifying every target on disk.
Reading a snapshot or an image runs no Lean, git or provider run and writes no
file.
Nothing here checks the notebook or writes its source or results; drawing a view
writes only Glitnir's own temporary and cache files, never the project. Saved
results are matched to the saved source result by result, so a gallery that
must publish only complete results should also compare the results file's
`source_sha256` with the snapshot's `sha256`.

Render the snapshot with the packaged renderer (`glitnir/preview/app`; a gallery
finds its assets with `glitnir.preview.editor.renderer_directory()`, never the
private `_APP`), and
export it with its **Export HTML**, through the same `window.glitnirHost`
interface the editor uses (`fetch`, `asset`, `prepareHTMLExport` and
`saveHTML`). `prepareHTMLExport` returns `{saved, token, siblings}`; for a gallery,
derive `siblings` with `sibling_exports` and bind `token` to the selected output
path until `saveHTML`. The exported page contains document and exact Lean-source
views, switches between them without scripts, and links only the sibling exports
named by that response. Answer `fetch` from the prepared data and refuse anything
else:

```python
import json
from pathlib import Path

from glitnir.service.static_export import (
    SavedNotebook,
    export_styles,
    sibling_exports,
)

with SavedNotebook(Path("path/to/Notebook.lean")) as notebook:
    snapshot = notebook.snapshot()  # GET /api/notebook
    views = {  # GET /api/view?cell=C&line=L: a drawing, or {"error": ...}
        f"{view['cell']}:{view['line']}": notebook.draw_view(view["cell"], view["line"])
        for view in snapshot["views"]
    }
output = Path("gallery/Notebook.html")
page = {
    "snapshot": snapshot,
    "views": views,
    "css": export_styles(),
    "siblings": sibling_exports(output.parent, snapshot["references"]),
}
Path("notebook.json").write_text(json.dumps(page))  # read by your renderer driver
```

### Optional notebook handoffs

`HandoffProvider` in `glitnir.providers.handoff` adds reviewed, non-proof notebook
requests through the same `glitnir.providers` entry point. `prepare` may read
capabilities, but must not mutate remote state. `submit` accepts the exact saved
envelope and a transient credential; it must support idempotent recovery and
must not launch agents. Neither method changes source or proof records. The
companion editor extension owns the review/status panel, destination confirmation,
private request journals and scoped secrets. An optional read-only `status` callback refreshes the
returned request task; provider discovery advertises this capability. The webview
receives only review fields and status, never credentials or API envelopes.

Optional companions register through editor API 1, returned by `activate()`.
`registerIntegration` adds local webview assets, backend environment selection,
readiness notifications and request handlers. Registration or removal closes
previews so a running backend never silently changes authority. Assets use the
core webview nonce and explicit resource roots. Core-only builds never load
companion assets. The generic Python handoff protocol remains in core; its
provider-specific review and recovery UI lives in the companion.

An optional `launch_review` handoff callback advertises `supportsLaunchReview`.
It receives a separately scoped credential and performs read-only preflight only;
it must never admit work. The panel exposes fixed policy and readiness blockers,
not API JSON. Executable launch and recovery require a separate reviewed
capability rather than changing submission semantics.
