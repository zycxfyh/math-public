# Lean checks on GitHub

The [Lean proof replay workflow](../.github/workflows/lean.yml) checks the
prospective merge on pull requests. It reads repository contents with a
read-only token and does not retain checkout credentials. Jobs run on fresh
GitHub-hosted Ubuntu VMs. The heavy entry point refuses local execution.

## What runs

- Every PR verifies current source checksums and reads the main results in
  [the catalogue](../lean/formalization.yaml). Documentation outside the proof
  and CI trees needs no Lean job.
- Changes inside a proof directory select that group. Height-three changes
  also select height four. Nested proof trees with their own toolchain,
  or both a standalone `PIN.txt` and `SOURCE-SHA256SUMS.txt`, use separate
  VMs. This isolates overlapping P070 module names and keeps the P036
  standalone Lean 4.35 proof independent of its 4.38 parent. Shared source
  folders such as P073's `n6` stay with their parent project.
- For `lean/formalization.yaml`, compare the complete main-result rows as
  multisets. Reordering and bibliography edits leave the targets unchanged.
  Changing a statement record selects its group, and moves select both the
  old and new groups. Unknown owners or an unreadable baseline select all.
  A change to the runner, scheduler or workflow selects all groups. CI tests
  and the CI guide alone need only the plan job.
- From **Actions → Lean proof replay → Run workflow**, leave the input at
  `all` or enter a directory relative to `lean/`, such as `erdos962-finite`
  or `p070-connected-six/threshold648-mod3`. A new PR revision supersedes the
  previous run. Select **fresh** for an explicit build from source.

## Publication checks

The [publication workflow](../.github/workflows/release-checks.yml) validates
`lean/formalization.yaml` against the pinned v0.4 schema after checking the
schema digest. In `sources`, choose an allowed relationship and explain
`other` in a `note`. The separate `related_formalizations` list permits
`builds-on`.

The main proof jobs build directly from the sources. When the standalone
[P070 threshold drivers](../lean/p070-connected-six/README.md#manual-replay-of-the-historical-thresholds)
change, the publication job also invokes those scripts. They share a
pinned Mathlib checkout and compile into isolated temporary directories.
The job compares each build order and the individual audit declarations
and axiom sets with the release records. A catalogue-only change skips
these additional builds.

## Reusing compiled dependencies

GitHub Actions restores one previous build archive per proof group. A
module key covers its logical name, source bytes, the exact keys of all
predecessors, platform, compiler and library pins, flags, and CI code.
Compute the keys in topological order. A changed module invalidates the
modules that import it, directly or indirectly. Other branches of the
dependency graph can still reuse their compiled objects.

Only expected object files are copied into a new build directory, and
their SHA-256 digests must match the stored inventory. Missing or damaged
objects force a rebuild of the affected dependency cone. A missing
archive or unusable inventory gives a cold build. This guards against
stale or damaged artifacts. Provenance relies on the GitHub runner and
[branch cache isolation](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#restrictions-for-accessing-a-cache).
Keep imports explicit in the source header and encode any new external
build input in the fingerprint before relying on reuse.

Every selected group runs the declaration audit, export and kernel replay,
even with a complete cache hit. The workflow saves compiler products only
after successful replay. Cache entries made on a pull request stay scoped
to that PR. A manual run on the default branch can seed its cache for
later PRs. To verify a release without using prior project objects, run
the workflow with **fresh** enabled. The pinned Mathlib cache still applies.

## Scheduling

GitHub assigns matrix jobs according to available hosted capacity. Within
each VM, the [scheduler](scheduler.py) releases a module as soon as all of its
imports have compiled. It prioritizes the longest remaining dependency path,
estimating each module's cost from a startup allowance and source size.
Independent modules can compile concurrently. A narrow dependency chain
can use the remaining threads inside a single Lean process.

At each completion the scheduler samples CPU affinity, cgroup v2 limits,
available memory and the maximum child RSS observed so far. It reserves
20% of memory (at least 1 GiB) and budgets at least 2 GiB per compiler
thread, increasing that estimate to 125% of the observed child peak when
needed. These are admission estimates, not hard limits on individual
processes. Low memory delays new launches. If no job can start for a minute
while the queue is idle, the check fails with a resource diagnostic.

## What a successful job establishes

Each VM verifies a pinned Lean release archive and compiler commit, obtains
the pinned Mathlib sources and the needed official cache entries, and builds
the selected modules in a fresh directory. For P059 it compares
two copies of Mathlib sources against the upstream revision. The Hughes and
Wang–Wu jobs compile the reachable prerequisites from their pinned projects.
The script resolves source imports directly and leaves the published replay
scripts and evidence unchanged.

A separate Lean file imports the listed modules and checks each declared name
against the defining module in Lean's environment. This catches stale file
paths even when a transitive import makes a name visible. Lean must report
the exact expected axiom set, contained in `propext`, `Classical.choice`
and `Quot.sound`. Record an empty set as `axioms: []`.

The final step calls `leanexport` with those explicit declarations, then
`leanchecker --from-export` on their dependency closure. This uses Lean's
own kernel. It checks the formal statements recorded in the catalogue.
Mathematical scope, correspondence with the papers and originality require
separate review. Job summaries show the group, counts and export size.

## Lightweight tests

With Python 3.11 or later and PyYAML, use `python -B -m unittest discover -s ci`
and `python -B ci/catalog.py` from the repository root. Neither command starts
Lean. The driver regression tests use Bash with stub commands and exercise
successful builds, a failure in the second module, incorrect pins, a changed
source, a missing object and a proof warning. They also check that existing
objects survive untouched.

When adding an independent proof group, include current source checksums,
a pinned toolchain and main results. Add new upstream revisions to
[toolchain.py](toolchain.py) and verify the corresponding release digests.
