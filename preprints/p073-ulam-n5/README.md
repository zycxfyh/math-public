# Five- and six-symbol Ulam anticodes outside lifted balls

For diameter at most two, excluding containment in any lifted ball gives
maximum size **18** for five symbols and **24** for six. In each case
the extremizers form four classes under symbol relabeling. There are
[180 labeled five-symbol families](#complete-extremizer-classification)
and [480 labeled six-symbol families](#six-symbol-extension).

## Five-symbol bound

A family of permutations of five symbols is an anticode of diameter
at most two when every pair has a common subsequence of length at
least three. A cylinder with two free symbols fixes the relative order
of the remaining three. A radius-one Ulam ball has a common center
with each member sharing a subsequence of length at least four.
These are precisely the two lifted-ball parameter choices with
free-symbol count plus twice the radius equal to two.

For five symbols the exact maximum for anticodes in neither type of lifted
ball is **18**. The upper bound in fact needs only exclusion of
cylinders: every five-symbol anticode of diameter at most two has
at most eighteen members or lies in a cylinder. A verified
18-member family lies outside both cylinder and radius-one families.

Normalize a nonempty anticode by relabeling one member to the identity.
The finite adjacency relation on all 120 permutations is verified
against the common-subsequence predicate. The proof covers every
clique through a binary include/exclude certificate, with leaves
either contained in a fixed cylinder or bounded by a coloring into
independent sets. Native mathematical soundness and exact kernel
checks discharge each branch. The final interface uses increasing
positions in both permutations and equality of their corresponding
symbols for the actual longest-common-subsequence condition.

## Sources and prior work

Yubo Sun, Xiaochen Zhao and Gennian Ge,
[The Ulam diametric problem for permutations: structure, exact bounds,
and stability](https://arxiv.org/html/2612.40620v1) (24 December 2026),
Example 2 gives the size-18 family used here: two fixed symbols have
a specified order, with at least two of the other three preceding
the first fixed symbol. Their Section 6 asks for the exact
maximum and characterization outside lifted balls. The matching
upper bound above, and the direct verification of exclusion from
both types in this section concern n=5,d=2. The six-symbol proof below
uses its own certificate.

Pat Devlin and Leo Douhovnikoff,
[Diametric problem for permutations with the Ulam metric
(optimal anticodes)](https://arxiv.org/abs/2403.02276),
JCTA 212 (2025), 106002, report direct computations for unrestricted
anticodes (arXiv Section 5). That is a different family from the one with
all lifted balls excluded here. The complete non-lifted-ball extremizer classification for n=5,d=2
is given below.

A [related note of 26 December 2026](https://www.transoperability.com/research/1396/)
([version 1.0.1](https://doi.org/10.5281/zenodo.25653226)) asks whether
the maximum is $6(n-2)$ for all $n \ge 5$ and describes a proposed
classification for $n \ge 6$. The proofs here establish the two
specified sizes independently of that computation. The general
question remains open here. No priority is claimed.

## Formal proof

[Original LCS and final bound/existence](../../lean/p073-ulam-n5/UlamLCS.lean),
[stronger noncylinder upper](../../lean/p073-ulam-n5/UlamResult.lean),
[certificate soundness](../../lean/p073-ulam-n5/UlamCheck.lean),
[explicit witness](../../lean/p073-ulam-n5/UlamWitness.lean),
[independent audit](../../lean/p073-ulam-n5/AuditUlam.lean),
[replay](../../lean/p073-ulam-n5/README.md) and
[verification](../../lean/p073-ulam-n5/VERIFICATION.md).
Lean 4.38.0-rc2, source version 2026-12-28.

## Complete extremizer classification

There are exactly **27** distinct size-18 non-lifted-ball anticodes
containing the identity permutation. Up to arbitrary relabeling of
the five symbols, but without identifying an anticode with its
reversal, they form **four** equivalence classes. There are in total
**180** extremal families, with individual orbit sizes
20, 120, 20 and 20. Every family in the normalized catalogue is
verified under the original longest-common-subsequence condition
and both lifted-ball exclusions.

The original clique upper-bound proof is strengthened to give
an explicit cover catalogue: augment the graph by a universal
dummy vertex to shift the previous bound by one, so the same
soundness checker proves that every original clique of size at
least eighteen is in a normalized cylinder or a listed 18-member
candidate. The catalogue uses ten normalized cylinders and
27 checked extremal rows. Every row contains identity and lies
outside radius-one balls, whose exact size is 17. The rows are
distinct and exhaustive after normalization.

Explicit symbol relabelings map rows into four representatives;
the invariant set of per-symbol position sums distinguishes them.
Symbolic double counting of incidences (family, member) gives
120·27 = 18·180. The corresponding normalized counts in the
four orbits are 3,18,3,3; the same identity gives their labeled
orbit sizes. This proves the finite classification without
enumerating the whole power set of permutations.

- [Original complete normalized catalogue](../../lean/p073-ulam-n5/UlamClassResult.lean)
- [Native validity of every catalogue row](../../lean/p073-ulam-n5/UlamClassValid.lean)
- [Exactly four relabeling classes](../../lean/p073-ulam-n5/UlamOrbitDistinct.lean)
- [27 normalized and 180 labeled extremizers](../../lean/p073-ulam-n5/UlamGlobalCount.lean)
- [Exact orbit sizes and incidence proof](../../lean/p073-ulam-n5/UlamOrbitCount.lean)
- [Independent original classification audit](../../lean/p073-ulam-n5/AuditUlamClass.lean)

The five-symbol release contains 56 original and 21 additional verified
modules in one pinned replay order. It answers the first question of
Sun, Zhao and Ge, Section 6, for (n,d)=(5,2).

## Technical preprint

[Version 0.1, 28 December 2026](v0.1/VERSION.md) -- [PDF](v0.1/paper.pdf), [Typst](v0.1/paper.typ), [AMS LaTeX](v0.1/paper.tex), [references](v0.1/references.bib).

## Six-symbol extension

The same first open question in Section 6 has also been verified exactly
at (n,d)=(6,2). Excluding common ordered four-symbol subsequence
cylinders and containment in any radius-one Ulam ball, the maximum
size is **24**. There are **16** maximum families containing identity,
exactly **four** ordinary symbol-relabeling classes, each of cardinality
120, for **480** labeled families in total.

The independent native audit verifies the original LCS semantics,
complete catalogue, row validity, exact relabeling classes and orbit
counts. The 105-source import closure contains 103 new modules and
the same two core modules already used for n=5. The five-symbol
technical preprint above remains the earlier n=5-only version.
General n,d and the separate unrestricted conjecture remain open.

- [Native six-symbol upper and completeness](../../lean/p073-ulam-n5/n6/UlamSixResult.lean)
- [Attainment, validity](../../lean/p073-ulam-n5/n6/UlamSixValidity.lean)
- [Four exact classes](../../lean/p073-ulam-n5/n6/UlamSixOrbitDistinct.lean)
- [16 normalized, 480 global](../../lean/p073-ulam-n5/n6/UlamSixGlobalCount.lean)
- [120 per class](../../lean/p073-ulam-n5/n6/AuditUlamSixExact.lean)
- [Replay and exact qualification](../../lean/p073-ulam-n5/n6/README.md).

## Updated technical preprint (v0.2)

[Version 0.2, 29 December 2026](v0.2/VERSION.md) combines the existing five-symbol and new six-symbol classifications -- [five-page AMS PDF](v0.2/paper.pdf), [LaTeX](v0.2/paper.tex), [alternate Typst](v0.2/paper.typ), [references](v0.2/references.bib). The earlier [v0.1](v0.1/VERSION.md) remains unchanged.
