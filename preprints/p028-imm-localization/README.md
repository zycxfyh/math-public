# A counterexample to preservation of image multiplication under localization

An R-module M is image multiplication (IMM) if the image of each
R-linear endomorphism of M is I·M for some ideal I of R.

**Theorem.** Over every field k there exists a commutative k-algebra R,
a finitely generated faithful R-module M that is not finitely presented,
and a multiplicative set S, such that M is IMM, yet S⁻¹M is not IMM over
S⁻¹R. The coefficient ring can even be Boolean (take k = F₂).

This gives a negative answer to Problem 9.2 of Violeta Leoreanu-Fotea
and Erisa Cumpăratu,
[Image Multiplication Modules over Commutative Rings](https://arxiv.org/html/2612.40528v1#S9.Thmtheorem2),
arXiv:2612.40528v1. Their Theorem 4.6 establishes localization ascent
under finite presentation.

## Construction and proof

Let R be the ring of eventually constant sequences ℕ → k, with
ε(r) the eventual value of r. In R² set K to be the submodule of
vectors whose values at coordinate n lie in one of the three lines
k(1,0), k(0,1), k(1,1), selected cyclically according to n modulo 3.
Set M = R²/K. An eventually constant vector in K must eventually be
zero since all three lines occur cofinally.

Lift the images of the two generators under any endomorphism of M
to a matrix A over R. The matrix preserves the three line conditions
coordinatewise. Since its entries eventually stabilize, its tail
matrix preserves all three distinct lines and is scalar. The
endomorphism induced on each one-dimensional coordinate quotient is
a scalar rₙ; these scalars eventually agree with the tail scalar,
so r belongs to R. The original endomorphism is multiplication by r
on M, and its image is (r)M. The two generators also detect every
nonzero scalar, giving faithfulness.

Let S be the multiplicative set of sequences with ε(r)=1. The tail
map ε exhibits S⁻¹R ≅ k, and the induced tail map of M exhibits
S⁻¹M ≅ k². In both cases multiplication by a sufficiently late
tail idempotent equalizes two representatives with the same tail.
The projection of k² onto its first coordinate has nonzero proper
image, neither of the two possible ideal multiples of k².

The submodule K has arbitrary finite-support nonzero vectors,
whereas each finitely generated submodule has a uniform finite support
bound. Thus K is not finitely generated, and the kernel criterion
for finite presentation proves that M is not finitely presented.
For the binary field, R is Boolean by coordinatewise idempotence.

## Formal theorem and replay

- [Original negative answer and Boolean specialization](../../lean/p028-imm-localization/IMM28Final.lean)
- [Actual R-module localization and IMM condition](../../lean/p028-imm-localization/IMM28Localization.lean)
- [Independent native consumer](../../lean/p028-imm-localization/IMM28IndependentAudit.lean)

The native definitions use Mathlib's Subring, Submodule, module
quotient, LinearMap, IsLocalization, IsLocalizedModule and
Module.FinitePresentation. Thus the terminal theorem verifies the
original endomorphism-image property, genuine ring and module
localization, finite generation, absence of finite presentation,
faithfulness, and failure of the localized property.

Exact Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679; six accepted modules.
The [verification digest](../../lean/p028-imm-localization/VERIFICATION.md)
records the actual independent import.

```bash
(cd lean/p028-imm-localization && lake update && lake exe cache get)
bash lean/p028-imm-localization/replay.sh
```
