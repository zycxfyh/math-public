# A rational Taylor counterexample to strict Koszul presentations

## Current editorial edition v0.2

[PDF](v0.2/paper.pdf) · [Editable LaTeX](v0.2/paper.tex) · [Version record](v0.2/VERSION.md) · [Proof and render evidence](v0.2/ARTIFACT.md) · [Render quality](v0.2/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.1/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


The localization of the rational polynomial ring at (x,y,z) maps onto its quotient by (x²,y²,xyz). This map is Koszul and admits no strictly Koszul presentation, giving a negative answer to Question 5.3.9 of Kalir, Pollicove and Watson. The proof exhibits a concrete Koszul derived-fibre witness, then excludes even the broader class of global presentations satisfying the relevant necessary conditions. It does not formalize unrelated higher A∞ operations.

## Research manuscript v0.1

[PDF](v0.1/paper.pdf) · [Editable LaTeX](v0.1/paper.tex) · [Version record](v0.1/VERSION.md) · [Proof and rendering record](v0.1/ARTIFACT.md)

The [immutable proof snapshot](https://github.com/zycxfyh/math-public/tree/34d6ac68362a9e358a13d49360c57c69bebd1e14/lean/p032-taylor-obstruction), [terminal Lean theorem](../../lean/p032-taylor-obstruction/P032OriginalSourceCounterexample.lean) and [qualification](../../lean/p032-taylor-obstruction/P032-ORIGINAL-SOURCE-PUBLIC-VERIFICATION.json) give the exact proof scope. The [official Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53250049100/job/164905121155) accepted 42 compiled modules and 104 catalogued declarations. No proofs were replayed while preparing this manuscript.

Credits: [Kalir, Pollicove and Watson](https://arxiv.org/abs/2612.39843v1), Question 5.3.9 and their earlier characteristic-two counterexample; [Briggs, Cameron, Letz and Pollitz](https://doi.org/10.1017/fms.2025.21), the Koszul criteria, dominant monomial case, Taylor DG construction and quadratic-presentation conditions. See the manuscript's contribution statement and the repository [contributions](../../README.md#contributions) and [NOTICE](../../NOTICE.md).
