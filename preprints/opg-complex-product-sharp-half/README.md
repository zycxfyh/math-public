# Sharp complex product–mean inequality and equality cases

## Current editorial edition v0.2

[PDF](v0.2/paper.pdf) · [Editable LaTeX](v0.2/paper.tex) · [Version record](v0.2/VERSION.md) · [Proof and render evidence](v0.2/ARTIFACT.md) · [Render quality](v0.2/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.1/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


For complex numbers in the closed unit disk and their arithmetic mean, the product deviation is bounded by half the sum of squared deviations. The constant 1/2 is optimal uniformly and individually for every length at least two. At length one every real constant works; for length two there is an exact algebraic identity; for length at least three equality requires a constant tuple.

The [original Open Problem Garden question](https://openproblemgarden.org/op/inequality_of_complex_numbers/) was posted by feanor in 2010 and marked solved after Fedor Petrov's 2011 existence proof. Christian Blatter's 2010 local coefficient observation is credited. The note proves the globally sharp constant 1/2, gives finite optimality witnesses, and determines the exact equality scope.

## Technical note v0.1

[PDF](v0.1/paper.pdf) · [Editable LaTeX](v0.1/paper.tex) · [Version record](v0.1/VERSION.md) · [Proof and rendering record](v0.1/ARTIFACT.md).

[Lean source group](../../lean/opg-complex-product-sharp-half/README.md), [native qualification](../../lean/opg-complex-product-sharp-half/NATIVE-PUBLIC-VERIFICATION.json), and [sharp constant](../../lean/opg-complex-product-sharp-half/OPGComplexProductOriginal.lean), [fixed-length optimum](../../lean/opg-complex-product-sharp-half/OPGComplexProductFixedSharp.lean), [equality cases](../../lean/opg-complex-product-sharp-half/OPGComplexProductStrictEquality.lean). Historical exact Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; ten source modules and 47 distinct declarations, unchanged. Attribution and rights follow [NOTICE](../../NOTICE.md) and the repository [contributions](../../README.md#contributions).
