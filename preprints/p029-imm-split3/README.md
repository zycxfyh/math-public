# Classification of faithful IMM modules over the fixed binary split ring

Let k be the two-element field and H = k^3. On R = k ⊕ H use
the multiplication (a,x)(b,y) = (ab,ay+bx), so H is the
three-dimensional square-zero maximal ideal. For the fixed ring R,
a module M is image multiplication (IMM) if each R-endomorphism's
image is I·M for an ideal I of R.

**Theorem.** There are exactly **107 ordinary R-linear isomorphism
classes** of finitely generated faithful IMM modules over this fixed
ring. Every such module is R-linearly isomorphic to exactly one
of the 107 pairwise distinct, finitely generated faithful IMM
representatives of the formal catalogue. For u = dim_k(M/HM) and
w = dim_k(HM), the counts by dimension pair are

| (u,w) | Number of R-linear isomorphism classes |
|---|---:|
| (1,3) | 1 |
| (2,2) | 70 |
| (3,2) | 35 |
| (3,1) | 1 |

The extreme cases are the regular module and its dual. In the middle
dimensions the defining action of H is represented as an injective
linear map from H to Hom_k(U,W). The proofs derive the representation
and the necessary scalar and image-coverage conditions from the
original module hypotheses, classify the marked action spaces
under the simultaneous domain/codomain change of basis, and
establish native R-linear exhaustiveness and distinctness.
The counts in the two middle dimensions split into 42+28 and
28+7, respectively.

This is fixed-ring equivalence, not equivalence allowing an
automorphism of R to transport its action. Nonsplit rings, other
fields' complete class counts, larger radicals and classification
modulo ring automorphisms are not covered.

## Sources and prior work

Violeta Leoreanu-Fotea and Erisa Cumpăratu,
[Image Multiplication Modules over Commutative Rings](https://arxiv.org/html/2612.40528v1#S9.Thmtheorem1),
arXiv:2612.40528v1, Theorem 6.12, Proposition 6.20,
Corollary 6.21 and Problem 9.1. The paper already determines
the four possible dimension pairs in the split case and proves
existence of all four; it asks for isomorphism classes. The exact
fixed binary classification above addresses this restricted instance
of that problem. It does not establish the general classification
or priority over possible other work.

## Formal proof

[Original R-only hypotheses and catalogue](../../lean/p029-imm-split3/SplitThreeOriginalFinal.lean),
[finite representative catalogue](../../lean/p029-imm-split3/SplitThreeFinalCatalog.lean),
[dimension cases](../../lean/p029-imm-split3/SplitThreeDimensionMiddle.lean),
[(2,2) classification](../../lean/p029-imm-split3/SplitThreeTwoTwoClassification.lean),
[(3,2) classification](../../lean/p029-imm-split3/SplitThreeThreeTwoClassification.lean),
[independent audit](../../lean/p029-imm-split3/AuditOriginalP029.lean),
[replay](../../lean/p029-imm-split3/README.md) and
[verification](../../lean/p029-imm-split3/VERIFICATION.md).
Lean 4.35.0, source version 2026-12-28.

## Technical preprint

[Version 0.1, 28 December 2026](v0.1/VERSION.md) -- [six-page PDF](v0.1/paper.pdf), [AMS LaTeX](v0.1/paper.tex), [alternate Typst](v0.1/paper.typ), [references](v0.1/references.bib).
