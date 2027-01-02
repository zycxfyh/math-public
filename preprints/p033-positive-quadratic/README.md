# A sharp degree bound for nonnegative quadratic plenary maps

> **Related Section 5 recurrence studies.** The separate [P036 plenary-recurrence dossier](../../lean/p036-rank5-squarezero/q0-native-435/README.md) and [companion manuscript](../p036-rank5-squarezero/recurrence/v0.2/paper.pdf) study conditional recurrence indices; they are not additional resolutions of Question 9.3 and are not counted again in this family.

Consider the weight-one squaring map in a finite-dimensional rational
baric algebra with a weight-one idempotent. In a fixed basis of its
weight-zero space, assume each coordinate is a nonempty sum of linear
and quadratic monomials with positive listed coefficients; absent
monomials have coefficient zero. There is no constant term.

## Results

Write n for the weight-zero dimension. The degrees of all polynomial
iterates are bounded precisely when feasible positive-integer degree
weights exist, equivalently when no quadratic dependency edge lies
inside a strongly connected component. In that case the degrees are at
most 2^(n-1), hence at most 2^(dim A-2) for the corresponding baric
algebra. A monic plenary recurrence on the weight-one hyperplane has
this same boundedness criterion, with the original principal/plenary
indexing bridged explicitly.

For every n >= 1 the chain F_0=x_0, F_i=x_(i-1)^2 attains the bound.
The constructed algebra has dimension and minimal principal rank both
n+1. Thus this family attains 2^(rank-2). This is not a rank-only bound
for arbitrary dimensions.

The upper bound follows from the positive degree recurrence: linear
terms require w_j <= w_i and quadratic ones require w_j+w_l <= w_i.
Compressing feasible weights to powers of two according to their
strict order preserves these inequalities. Conversely, reachability
counts produce such weights in the absence of an internal quadratic
edge. The polynomial semantics use actual rational MvPolynomial
support and substitution; a finite-dimensional bounded-degree space
gives the monic identity, and recurrence shifting plus polynomial
extensionality proves the converse. The explicit chain gives exact
degree growth and minimal principal rank via successive-coordinate
differences in its principal powers.

The nonnegative, fixed-basis hypothesis is substantive: cancellation
in signed coefficients breaks the graph-degree criterion. The signed
shear control has bounded degree and is not a counterexample to the
general dimension bound. No unrestricted answer to Question 9.3 is
established.

## Sources and prior work

Dmitri Piontkovski and Fouad Zitan,
[Principal and plenary train algebras: roots and idempotents](https://arxiv.org/html/2612.40168v1#S9)
(24 December 2026), Question 9.3 and the weight-one identities in
Section 1. Proposition 3.5 already gives the unrestricted connection
between the plenary condition and local finiteness, while Proposition
4.6 concerns structural low-degree cases.

Furter and Maubach, [Locally finite polynomial endomorphisms](https://www.math.u-bordeaux.fr/~jpfurter/locallyFinitePolynomialEndomorphisms.pdf),
J. Pure Appl. Algebra 211 (2007), 445-458, provides related theory
in dimension two. The result here gives the explicit sharp graph-based
bound in the stated nonnegative quadratic class and the original
principal-rank bridge.

## Formal proof

[Original Q9.3 restricted bound and exact rank](../../lean/p033-positive-quadratic/OriginalTrainAnswer.lean),
[graph criterion](../../lean/p033-positive-quadratic/GraphCriterion.lean),
[original monic equivalence](../../lean/p033-positive-quadratic/OriginalTrainEquivalence.lean),
[replay](../../lean/p033-positive-quadratic/README.md), and
[native verification](../../lean/p033-positive-quadratic/VERIFICATION.md)
(Lean 4.38.0-rc2, source version 2026-12-28).

- [A sharp degree bound and a graph criterion for nonnegative quadratic plenary maps, v0.1 (PDF)](v0.1/paper.pdf) · [version and sources](v0.1/VERSION.md).

## Principal-rank bound and full homogeneous original identity

For the fixed-basis nonnegative rational quadratic and linear coordinate multiplication of the previous artifact (no constants and each output coordinate has nonempty support), actual polarized principal powers admit a monic identity on weight one if and only if there is no quadratic dependency edge inside a strongly connected component, if and only if there is a normalized monic plenary identity. The normalized principal identity is equivalent to the full homogeneous principal identity on all weights, including weight zero. For a monic principal relation of top zero-based index m>0 (human principal degree m+1, and human rank m+1 when minimal), the total degree of every coordinate of every weight-one plenary iterate is bounded by 2^min(n-1,m-1), where n is the number of weight-zero coordinates. Thus for minimal principal rank r=m+1, the rank-only bound is 2^(r-2) and the combined bound is 2^min(dim A-2,r-2) for n>=1. The native argument uses the exact no-cancellation degree recurrence for polarized principal multiplication, shift of the actual polynomial relation in a finite-dimensional degree subspace, attained maximum principal degrees and weights given by powers of two. Homogenization covers the zero-weight fibre via polynomial vanishing on all nonzero rationals. The earlier chain family attains the bound with exact minimal human principal rank n+1 and has a full homogeneous principal identity; the quadratic self-cycle lacks such an identity. This does not cover signed maps in general, constants or coordinates with empty support, or settle unrestricted Question 9.3.

Classical related prior: V. M. Abraham, [Linearizing Quadratic Transformations in Genetic Algebras](https://doi.org/10.1112/plms/s3-40.2.346), Proceedings of the London Mathematical Society (1980), Section 3, Theorem 2 and Proposition 1 on exponential weights for generic triangular genetic transformations. T. Smith, [Infiniteness and Boundedness in 0L, DT0L, and T0L Systems](https://doi.org/10.1007/978-3-642-37064-9_47), LATA 2013, studies boundedness/branching of parallel grammars, related to support-degree recurrences. These are prior on weighting and bounded branching mechanisms, not claims of having the exact present original principal-rank identity theorem. No priority claim. The original companion paper's unrestricted Proposition 3.5 gives the known plenary/local-finiteness equivalence.

[Exact principal-degree polynomial bridge](../../lean/p033-positive-quadratic/PrincipalPolynomialBridge.lean), [principal/plenary equivalence](../../lean/p033-positive-quadratic/PrincipalMonicRelation.lean), [full homogeneous identity and rank bound](../../lean/p033-positive-quadratic/PrincipalHomogeneousBridge.lean), and [independent sharpness/zero-weight/negative controls](../../lean/p033-positive-quadratic/IndependentPrincipalRankAudit.lean). This subsequent artifact is separate from the existing v0.1 manuscript.

- [A sharp degree bound and a graph criterion for nonnegative quadratic plenary maps, v0.2 (PDF)](v0.2/paper.pdf) · [version and sources](v0.2/VERSION.md).

## General nonnegative quadratic maps with constants and zero coordinates

For arbitrary finite fixed-basis nonnegative rational polynomial maps of total degree at most two, constants and identically zero output coordinates are now allowed. Actual polynomial nonzero support and positive-degree support stabilize jointly at time T<=n-a, with n the coordinate count and a the final active (positive-degree) count. In the stable active graph, delete terms with a vanishing factor; a surviving quadratic with exactly one active factor gives an ordinary linear degree dependency, while a surviving term with two active factors gives two marked quadratic dependencies. The normalized monic plenary identity exists if and only if polynomial iterate degrees are bounded, if and only if this stable active support has no marked quadratic dependency inside a strongly connected component. The sharp uniform dimension bound for bounded degrees is 2^(n-1) when n>=1. A full homogeneous principal monic identity (including weight zero) instead exists if and only if the raw support has no internal quadratic dependency in an SCC (added linear self-loops for the old support nonemptiness API do not affect this criterion). It implies plenary boundedness, but the reverse fails: the literal map F(x,y)=(xy,1) has F²=F and a normalized monic plenary identity, but no homogeneous principal identity. In the principal case, for a positive top zero-based relation index m (human degree m+1), actual plenary coordinate degree <=2^min(n-1,m-1); for human minimal principal rank r=m+1 this gives 2^(r-2) and the combined dimension bound. The native proof uses attained maxima of principal polynomial degrees without assuming monotonicity once constants/zeros are allowed. Actual zero and nonzero constant support controls, generalized monic separation and literal embedding of the earlier exact-rank chain prove the exact scope and sharp dimension/rank bound. No unrestricted signed Question 9.3 claim.

Related classical prior: T. Smith, [Infiniteness and Boundedness in 0L, DT0L, and T0L Systems](https://doi.org/10.1007/978-3-642-37064-9_47), LATA 2013 (branching and mortality in parallel grammars); V. M. Abraham, [Linearizing Quadratic Transformations in Genetic Algebras](https://doi.org/10.1112/plms/s3-40.2.346), Proceedings LMS (1980), Section 3 Theorem 2 and Proposition 1 (exponential weights for triangular genetic maps). Zero coordinates are failed rather than empty productions in the grammar analogy. The present statement concerns exact support versus degree, the different live and raw SCC predicates, finite transient bound and principal-rank application. These earlier weighting and branching ideas are not asserted as new; no priority claim.

[Actual polynomial support stabilization](../../lean/p033-positive-quadratic/ConstantsPolynomialSupport.lean), [stable degree recurrence and bound](../../lean/p033-positive-quadratic/ConstantsStableDegree.lean), [full homogeneous raw-cycle criterion](../../lean/p033-positive-quadratic/ConstantsHomogeneous.lean), [plenary live-cycle criterion](../../lean/p033-positive-quadratic/ConstantsPlenaryMonic.lean), and [independent original controls and sharpness](../../lean/p033-positive-quadratic/IndependentConstantsAudit.lean). This subsequent artifact is separate from the existing v0.2 manuscript.

- [A sharp degree bound and a graph criterion for nonnegative quadratic plenary maps, v0.3 (PDF)](v0.3/paper.pdf) · [version and sources](v0.3/VERSION.md).
