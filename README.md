# Mathematics research

An incremental public record of mathematical research, including scoped
proofs, explicit examples and counterexamples, and manuscripts. We retain
the original problem statement and prior-work attribution for each result.
A result proved under additional hypotheses is not a resolution of the
unrestricted problem.

## Navigating the collection

The [results catalogue](CONTENTS.md) organizes distinct research families
by mathematical subject (MSC2020), with proposed arXiv subjects, contribution and method tags, and recorded native Lean qualification. It links the precise scopes and proofs. Research manuscripts, technical notes, and successive PDF versions are counted separately.

- [Manuscripts and versions](preprints/): separate research manuscripts and technical notes with versioned
  PDFs, editable sources, and evidence notes.
- [Lean source catalogue](lean/formalization.yaml): declarations, exact
  dependency revisions, and recorded verification status.
- [Proof directories](lean/): source files, scope and reproducibility
  instructions, and public verification records.
- [Attribution and licensing](NOTICE.md): original authors and upstream
  source credits, with applicable licenses.

## How the work was produced and checked

AI agents contributed to research, proof development, and manuscript
preparation. Native Lean acceptance and the accompanying independent
verification records refer to the indicated source and dependency pins,
not to independent human review. Archived verification is distinct from
a fresh public checkout replay; see each result for its actual status.
Some mathematical applications have a separately identified uncompiled
original-library interface. No private logs or compiled objects are needed
to read the published statements.

## Versions and citations

The collection is extended incrementally; earlier proof and manuscript
versions are retained. Cite the specific paper version and immutable
proof commit, with the original mathematical sources credited in the
corresponding notes. The Git history records changes to the collection.

**Archived research release:** [batch01](https://github.com/zycxfyh/math-public/releases/tag/research-2026.12.30-batch01) ([version DOI](https://doi.org/10.5281/zenodo.25774139), [concept DOI](https://doi.org/10.5281/zenodo.25774138)) preserves exact commit `91e00c65d5067c2d214cc8f310c8dca95d81833b`. Cite the version DOI for this snapshot; later main-branch increments are not included until a separately qualified archival release. Major GitHub releases are archived by the authorized Zenodo integration.
