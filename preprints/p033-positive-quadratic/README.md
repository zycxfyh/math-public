# A sharp degree bound for nonnegative quadratic plenary maps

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
