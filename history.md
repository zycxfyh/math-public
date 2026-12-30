# Versions and citation history

[Collection](README.md) · [Current results](CONTENTS.md) · [Git history](https://github.com/zycxfyh/math-public/commits/main/) · [Releases](https://github.com/zycxfyh/math-public/releases)

Use the [research log](https://zycxfyh.github.io/math-public/updates.html)
to filter recent commits by project and file type. Subscribe to the
[Atom feed](https://zycxfyh.github.io/math-public/updates.atom) to follow changes.

## Citing one result

1. Open its [research notes](preprints/README.md). Check the hypotheses and credit the original problem authors.
2. Choose the version you read. Its `VERSION.md` identifies the PDF. `ARTIFACT.md` describes the evidence. Some families have more than one manuscript.
3. Give the commit, proof group and Lean declaration for the result you used. If the proof changed after the PDF, cite the two separately. The [Proof Atlas](atlas/README.md) exports version-specific BibTeX and opens pinned source lines.

For [source-only projects](lean/README.md), cite the project notes,
research commit, declaration and proof group directly. For example,
[the six-clique seed](lean/p074-claw-seed-bound/README.md) was published
[after batch01](https://github.com/zycxfyh/math-public/commit/b43bf7c339db7b9f75a57c2f5688185d0e7f1517).
The browser's connected example is a separate calculation.

For example, the [v0.8 manuscript](preprints/p065-bipartite-profile/v0.8/VERSION.md)
was in batch01. The [v0.9 manuscript](preprints/p065-bipartite-profile/v0.9/VERSION.md)
was added [after the archive](https://github.com/zycxfyh/math-public/commit/5e1f22df9ba3b704452ec116f798bf5040119710).
Assigning the batch01 DOI to v0.9 would identify the wrong document.

## Batch01

The [archived research release](https://github.com/zycxfyh/math-public/releases/tag/research-2026.12.30-batch01)
preserves [`91e00c65d5067c2d214cc8f310c8dca95d81833b`](https://github.com/zycxfyh/math-public/tree/91e00c65d5067c2d214cc8f310c8dca95d81833b).
It contains 23 research families, 22 research manuscripts and four
technical notes, with 61 primary PDF versions. The proof collection at
that commit has 3,566 physical Lean sources and 984 catalogued declarations.

| Identifier | What it identifies |
| --- | --- |
| [10.5281/zenodo.25774139](https://doi.org/10.5281/zenodo.25774139) | The archived version at the commit above |
| [10.5281/zenodo.25774138](https://doi.org/10.5281/zenodo.25774138) | The version series |
| [Snapshot](ARCHIVE-SNAPSHOT.json) · [SHA-256 manifest](ARCHIVE-SHA256SUMS.txt) | Files in the archived payload |

The [citation record](CITATION.cff) identifies batch01. The repository
continues to grow between archival releases. The authorized Zenodo
integration archives major GitHub releases.

## After batch01

Selected examples illustrate why a manuscript version, a proof revision
and a change to the attribution record each need their own reference.

- **Manuscript.** The all-exponent maximizer result appears in [balanced partitions v0.9](preprints/p065-bipartite-profile/v0.9/).
- **Proof.** The [v0.3 technical note](preprints/first-nonzero-half-code/v0.3/) treats a sharp forward constant. The [integer inverse result](https://github.com/zycxfyh/math-public/commit/a378518cbc099b1a503353047cca9793dfbd885f) and [real-constant extension](https://github.com/zycxfyh/math-public/commit/cea3d3c0d7967d9ec3a69adebe012b28926cfbd0) were published later.
- **Attribution.** The [notes for Erdős 962 and 938](https://github.com/zycxfyh/math-public/commit/773da76c3867108080f94813d6601886d4610831) clarify earlier computational work.
- **Partial refinement.** [Later Lean work](lean/zelinsky-nine-prime/Q11-SCOPE.md) restricts the possible prefixes of a counterexample in the nine-prime (3, 11) case. The [v0.1 paper](preprints/zelinsky-nine-prime/v0.1/) predates this change. The remaining prefixes are necessary conditions.

[Compare batch01 with main](https://github.com/zycxfyh/math-public/compare/91e00c65d5067c2d214cc8f310c8dca95d81833b...main)
for the full Git diff. Run `python -B -m atlas changes` in a full clone to
verify the archived payload and list changes by research family. Add
`--json` for individual file and declaration records. Historical verification
records apply to the revisions they name. See the [replay guide](ci/README.md)
for a new check.
