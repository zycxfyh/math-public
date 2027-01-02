# Manuscripts and technical notes

<!-- Generated with python -B -m atlas guides. Edit atlas/families.toml or atlas/guides.py. -->

[Collection](../README.md) · [Exact scopes and latest PDFs](../CONTENTS.md) · [Lean projects](../lean/README.md) · [Interactive edition](../atlas/README.md)

Each heading opens the research notes, including attribution and scope. The version folders retain the PDF, editable source, version record and evidence notes. Some families have a companion paper. Technical notes document existing proofs.

The Lean links below are starting points. A newer proof can go beyond the latest manuscript. For citations, check the version record and [archive boundary](../history.md).

For results published as Lean sources without a paper, see [source-only projects](../lean/README.md#source-only-projects).

## Combinatorics and graph theory

### [Abelian Cayley extrema for Erdős #934](erdos934-abelian/README.md)

At line diameter at most three, the edge maxima are 42 and 114 for degree bounds four and six. Each bound has two extremal graph classes. These maxima apply only to connected abelian Cayley graphs. Larger examples exist among general graphs.

Manuscript · 05C35 · [All versions](erdos934-abelian/) · [Lean source](../lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean)

### [Vertex-deletion perfect matchings](lovasz-deletion-matchings/README.md)

Count vertices of degree at least three. With three deletion tests, two such vertices first occur at order seven. With four tests, five first occur at order thirteen. The graph is edge-minimal for the required perfect matchings. Each test deletes at most one vertex.

Manuscripts · 05C70 · [All versions](lovasz-deletion-matchings/) · [Lean source](../lean/lovasz-deletion-matchings/LovaszOrderedRootNative.lean)

### [Prescribed odd-degree spanning trees](wang-wu-ore-trees/README.md)

A local construction gives a subcubic spanning tree with exactly the prescribed even, nonempty set of odd-degree vertices under the Wang–Wu hypotheses. An alternative proof of a previously solved problem. The charged-work estimate has additional assumptions.

Technical note · 05C05 · [All versions](wang-wu-ore-trees/) · [Lean source](../lean/wang-wu-ore-trees/MathResearch/Progress.lean)

### [Higher-connectivity clique isolation](p076-connected-isolation/README.md)

Families of graphs assembled from q blocks have total clique isolation number 2q. The construction controls both connectivity and order. The exact minima concern the specified block families. A universal sharp upper bound remains outside the result.

Manuscript · 05C69 · [All versions](p076-connected-isolation/) · [Lean source](../lean/p076-connected-isolation/ConnectedExtremal.lean)

### [Five- and six-symbol Ulam anticodes](p073-ulam-n5/README.md)

Independent finite Lean certification at diameter two outside both lifted-ball types: maxima 18 on five symbols and 24 on six, each with four extremal symbol-relabeling orbits. Jung's earlier computation (DOI 10.5281/zenodo.25737799) reports outside-cylinder 18 at n=5 and the (n−1)²+1 bound for n≥6; Sun, Zhao and Ge give a prior 18-member witness. Our result excludes both lifted-ball types. This does not resolve general n,d or the unrestricted 20/30 cases.

Manuscript · 05D05 · [All versions](p073-ulam-n5/) · [Lean source](../lean/p073-ulam-n5/n6/UlamSixValidity.lean)

### [Wild-matching Ramsey stability](p062-wild-matching-stability/README.md)

For nonbipartite graphs that stay connected after deleting any matching, the log ratio of wild and ordinary Ramsey numbers tends to one in natural density. Pointwise convergence requires further hypotheses, for example a suitable vertex deletion to a forest. The general conjecture remains open.

Manuscript · 05C55 · [All versions](p062-wild-matching-stability/) · [Lean source](../lean/p062-wild-matching-stability/WildRamseyOriginalDensity.lean)

### [Strict oriented diameter of Abelian Cayley graphs](p059-abelian-cayley/README.md)

A translation-invariant orientation gives directed distances ℓ satisfying ℓ(degree + 1) < 3|G| for the specified finite abelian Cayley graphs. The inverse-closed generating set excludes zero and involutions. Cartesian extensions have their own hypotheses.

Manuscript · 05C12 · [All versions](p059-abelian-cayley/) · [Lean source](../lean/p059-abelian-cayley/CayleyOrientation.lean)

### [Connected six-edge partitions of inflated bipartite cubic skeletons](p070-connected-six/README.md)

For the specified two-terminal inflation of an arbitrary finite simple cubic skeleton, connected six-edge partitionability is equivalent to bipartiteness, for any endpoint ordering. Both directions are formally checked. A separate refinement gives general counterexamples with 153s edges for every s ≥ 537. The prior necessity on the original 2-edge-connected class is Lemma 6.2. The inflation has two-edge cuts; the iff is not the general three-edge-connected conjecture. The separate threshold 537 is sufficient, not an established optimum.

Manuscripts · 05C70 · [All versions](p070-connected-six/) · [Lean source](../lean/p070-inflation-iff-438/ConnectedSixRawExtraction.lean)

### [Balanced partitions of bipartite graphs for finite real powers](p065-bipartite-profile/README.md)

For k ≥ 3, m ≥ 2 and every finite real p ≥ 1, at most k candidate smaller shores recover all maximizers of the balanced partition profile. The global result concerns bipartite graphs. The later cut-defect exclusion is conditional. The real comparison bound is not a bit-complexity bound.

Manuscript · 05C35 · [All versions](p065-bipartite-profile/) · [Lean source](../lean/p065-bipartite-profile/ProfileRowArgmax.lean)

### [One-edge nearest neighbor in recursive separation-query graphs](q810-separation-query/README.md)

For finite labelled graphs admitting a supplied recursive split certificate with subsingleton leaves and nonempty complete-join or no-cross-union shores, and at least two labels, a nearest distinct graph among all distinct comparison graphs is attained by one unordered edge toggle. Actual native separation-query metric, restriction, internal join, cross-deletion geometry/count and union metric transport. Scoped positive result for Harviainen–Parviainen–Sharma Conjecture 1. Prior chain Theorem 2, classical decomposition, and the 5 October 2026 endpoint criterion, complete-multipartite overlap and reported n=2–7 checks credited (not independently reproduced). No all-minimizer characterization, general cograph/P4-free equivalence, full Conjecture 1, Bayesian DAG Conjecture 2 or exact numerical nearest-distance recurrence.

Manuscript · 05C75 · [All versions](q810-separation-query/) · [Lean source](../lean/q810-separation-query/Q810Recursive.lean)

## Order, lattices and ordered structures

### [Non-cancelling intersections height boundary](nci-height-boundary/README.md)

The dated 28 December 2026 version gives left-linear existence at height at most three. Wilhelm v3 (31 December 2026, Theorem 36) proves the stronger exact Möbius-occurrence statement; the height-four counterexample was previously known. Height counts strict edges. The positive proof is an earlier dated independent concurrent formalization without the exact-occurrence strengthening. Height four independently formalizes a known refutation.

Manuscript · 06A07 · [All versions](nci-height-boundary/) · [Lean source](../lean/nci-height3/Height3RawSubfamilies.lean)

## Number theory

### [Zelinsky’s nine-prime cases](zelinsky-nine-prime/README.md)

For primitive non-deficient n with nine distinct prime factors and 3 ∤ n, some exact prime power pᵃ in n satisfies pᵃ⁺¹ < 2 rad(n). The (3, 5), (3, 7) and (3, 11) cases remain open. After v0.1, Lean narrowed the last case to three possible four-prime prefixes.

Manuscript · 11A25 · [All versions](zelinsky-nine-prime/) · [Lean source](../lean/zelinsky-nine-prime/Q11Refinement.lean)

### [Erdős #962 and the 209 plateau](erdos962-finite/README.md)

k(N) equals 209 precisely from 9,176,328 through 11,687,024. At the very next integer it jumps to 238. This finite result includes starting positions and a histogram. The note credits earlier numerical witnesses.

Technical note · 11N25 · [All versions](erdos962-finite/) · [Lean source](../lean/erdos962-finite/Plateau962.lean)

### [Erdős #938 powerful numbers](erdos938-finite/README.md)

The interval from 10¹⁹ + 1 through 10¹⁹ + 10¹⁵ contains 343,536 powerful numbers. No three consecutive terms wholly inside it form an arithmetic progression. A local certificate for an interval covered by a prior census. Triples crossing either endpoint are outside the check.

Technical note · 11B25 · [All versions](erdos938-finite/) · [Lean source](../lean/erdos938-finite/Count938Data/Result.lean)

## Commutative algebra

### [Weaver Q5.1 and one-dimensional Q5.2](p031-faithful-trace/README.md)

For a one-dimensional Noetherian local domain the faithful trace equals the conductor. The Hilbert–Samuel quotient constant has a maximum exactly when normalization is finite. Both statements use the stated one-dimensional Noetherian local domain. Q5.2 does not extend here to arbitrary one-dimensional Cohen–Macaulay local rings or higher dimensions; the finite-normalization equality follows from earlier work.

Manuscript · 13C14 · [All versions](p031-faithful-trace/) · [Lean source](../lean/p031-faithful-trace/OriginalWeaver.lean)

### [IMM localization, Problem 9.2](p028-imm-localization/README.md)

Over every field, a finitely generated faithful image multiplication module can lose that property after localization. The constructed modules are not finitely presented. The finite-presentation hypothesis matters.

Manuscript · 13C13 · [All versions](p028-imm-localization/) · [Lean source](../lean/p028-imm-localization/IMM28Final.lean)

### [Faithful IMM modules over a split ring](p029-imm-split3/README.md)

Over any field, the fixed split ring with a three-dimensional square-zero radical admits an explicit classification. Over the two-element field there are 107 classes. Version 0.2 covers arbitrary fields with the ring fixed, without quotienting by ring automorphisms. The earlier binary edition remains archived.

Manuscript · 13C05 · [All versions](p029-imm-split3/) · [Lean source](../lean/p029-imm-split3/FieldCatalog.lean)

### [A rational Taylor counterexample to strict Koszul presentations](p032-taylor-obstruction/README.md)

The rational localization quotient by (x²,y²,xyz) has an explicit Koszul derived-fibre witness. Its top Taylor differential rules out even the global necessary strict-presentation data. One explicit counterexample to KPW Question 5.3.9. The terminal excludes a broader global class by restriction of actual differential, binary identities and source unary closure; no generic higher-A∞ library.

Manuscript · 13D02 · [All versions](p032-taylor-obstruction/) · [Lean source](../lean/p032-taylor-obstruction/P032OriginalSourceCounterexample.lean)

## Nonassociative algebra

### [Nonnegative quadratic plenary maps](p033-positive-quadratic/README.md)

A strongly connected component test detects bounded degree growth. In the basic n-coordinate setting, the sharp degree bound is 2ⁿ⁻¹. The basic criterion uses nonnegative rational coefficients in a fixed basis. Constants and zero coordinates require the stated variants.

Manuscript · 17D92 · [All versions](p033-positive-quadratic/) · [Lean source](../lean/p033-positive-quadratic/OriginalTrainAnswer.lean)

### [Monogenic rank-five square-zero ideal subclass](p036-rank5-squarezero/README.md)

Restricted original Q5.13 canonical-basis and structural-obstruction results, now including the characteristic-zero dimension-seven fixed half-root cubic subcase with a stable square-zero four-space. Separate related plenary recurrence/index and polynomial-coordinate-degree studies address different questions. The canonical basis theorem assumes the stated stability conditions and characteristic other than two or three; the new seven-dimensional result additionally needs characteristic zero, rank at most five, and the fixed cubic relation; the original unrestricted Q5.13 remains open. Characteristic-three studies lie outside the original characteristic assumption. Recurrence index neither implies geneticity nor equals polynomial-coordinate degree.

Manuscripts · 17D92 · [All versions](p036-rank5-squarezero/) · [Lean source](../lean/p036-rank5-squarezero/RankFiveHalfRootOriginal.lean)

## Real functions and inequalities

### [Sharp complex product–mean inequality and equality cases](opg-complex-product-sharp-half/README.md)

Best constant 1/2 for every positive finite length uniformly on the complex unit disk, least constant also individually for every n at least two; n=1 all real constants, n=2 exact identity, n at least three equality only for constant tuples. Original existence already solved; prior local quadratic observation credited. No unproved cosine characterization.

Technical note · 26D15 · [All versions](opg-complex-product-sharp-half/) · [Lean source](../lean/opg-complex-product-sharp-half/OPGComplexProductOriginal.lean)

## Geometry and metric spaces

### [First-nonzero half coding of integer row pairs](first-nonzero-half-code/README.md)

The least forward constant is two in every positive dimension. A different construction attains the sharp inverse constant four in dimension two, even for real constants. Fixed-length codes preserve column sums and identify simultaneous row swaps. The inverse optimum in higher dimensions is not asserted. The inverse result follows the v0.3 note.

Technical note · 51F30 · [All versions](first-nonzero-half-code/) · [Lean source](../lean/first-nonzero-half-code/reverse-sharp-435/HLHalfReverseTwoLower.lean)

## Discrete geometry

### [Exact covers of the real four-cube](p064-exact-cover4/README.md)

Of 65,536 vertex sets, exactly 16 need four affine hyperplanes. They are the sets missing just one vertex. Every other set needs at most three. The lower bound allows arbitrary real coefficients. The witness table alone does not give all minimum cover sizes or settle the asymptotic problem.

Manuscript · 52C35 · [All versions](p064-exact-cover4/) · [Lean source](../lean/p064-exact-cover4/OriginalCover4.lean)

## Computer science and algorithms

### [Matching-count comparison depths](p020-matchcount/README.md)

For the second smallest of 2m keys, announcing how many matched pairs lie in the first two saves exactly one comparison in the worst case. The rank-two statement takes m ≥ 2. Higher ranks have separate finite and conditional results. The general asymptotic question is open.

Manuscript · 68Q25 · [All versions](p020-matchcount/) · [Lean source](../lean/p020-matchcount/AuditOrdinaryRank2.lean)

## Game theory

### [Normal (6,5) finite-deck onset](hughes-normal65-onset/README.md)

With 18 cards the game is a draw. The first player wins for every finite deck of at least 19 cards. This settles the eventual threshold clause of Hughes’s finite normal-play question for (6, 5).

Manuscript · 91A46 · [All versions](hughes-normal65-onset/) · [Lean source](../lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean)

### [Literal P-free comparison without integers](p077-pfree-without-integers/README.md)

Under the literal hereditary hypotheses the only eligible tester is zero, so comparison reduces to the two outcome predicates. Davies–Miller–Milley (2025), arXiv:2506.05257v1 §5, already identify zero as the only strict P-free dicot and the trivial P-free subgroup criterion when 1 is absent. Lean independently formalizes the explicit generic ordinary-form predicates and comparison reduction. The manuscript’s application to the original library has no compiled API bridge.

Manuscript · 91A46 · [All versions](p077-pfree-without-integers/) · [Lean source](../lean/p077-pfree-without-integers/PFreeSemantic.lean)
