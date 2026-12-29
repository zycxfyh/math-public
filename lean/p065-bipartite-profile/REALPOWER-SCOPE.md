# Exact balanced bipartite partition profile for every finite real p ≥ 1

An increment on the 20 already verified P065 modules. This artifact uses the same
Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 pin.
Original problem: Li, Li, Wang, Wang, arXiv:2612.40887v1, Problem 1.5,
https://arxiv.org/html/2612.40887v1. Their Theorem 1.6 treats the infinity norm;
Theorem 1.7 reduces the general triangle-free extremum to complete bipartite graphs
for sufficiently large fixed p depending on k and sufficiently large n. 
Prior Wu, arXiv:2610.25902v1, https://arxiv.org/html/2610.25902v1, equation (1),
Proposition 2.1 and Theorem 1.1: exact k=2 integer profile, general triangle-free
bisection extremizers for fixed p>2 and sufficiently large n, and earlier p≤2 bounds.
The present result extends only the **bipartite** profile to all finite real p≥1,
all finite multiples n=km, m>0 and arbitrary positive k. It does not resolve the
whole triangle-free problem for all p, or repeat the original infinity-norm theorem.
No priority claim.

## Exact theorems
For K_{a,km-a}, 0≤a≤km, let x_i be the left-shore sizes of the balanced parts.
The powered objective is ∑ F(x_i), F(x)=[x(m-x)]^p, subject to integer 0≤x_i≤m,
∑x_i=a. Every such quota vector is a native balanced graph partition.
For a low orientation:
- If a=km, include 0.
- Otherwise r=floor(a/m), t=k-r-1, b=a-rm. For each z∈{0,…,floor(m/2)}, compute
  d=floor((b-z)/t), e=(b-z) mod t for t>0, or d=e=0 for t=0, with b-z nonnegative.
  Require the exact mass b=z+td+e<m, 2d≤m, and 2(d+1)≤m if e>0.
  Include F(z)+(t-e)F(d)+eF(d+1). For t=0 require b=z.
- Include also the low orientation for complementary mass km-a.

The minimum of these candidates is exactly the original powered minimum, and the
maximum over a equals the maximum among all bipartite graphs of order km.
There are at most 2(floor(m/2)+2) finite candidate values per shore. The actual
ell_p maximum is the 1/p power of this attained nonnegative quantity.
For real p these are finite mathematical comparisons; no executable exact
comparison of arbitrary real numbers is claimed. Positive integer p admits exact
executable natural-number powers and list comparisons, with fully proved cast
equivalence to the real profile. Thus an O(m) candidate count (and arithmetic
evaluation count) per shore, O(km²) across all shores; bit complexity depends
on exponent/value sizes. At a positive maximum, every maximizing bipartite
graph is complete bipartite on its actual two shores, and its shore profile
must be maximizing. Positivity is required: zero-valued cases are not classified
by this last statement.

Key native declarations are in SparsePartition.RealPower:
original_norm_maximum (the actual ell_p norm); original_bipartite_maximum
(powered objective); native_minimum; linear_candidate_bound;
minimumNat_cast and maximumNat_cast; norm_extremizer_complete.
The graph cost uses the original SimpleGraph induced unordered edgeSet.ncard,
not a directed edge count.

## Proof
Use a cost minimizer maximizing ∑x_i² among minimizers, possible on the finite
quota domain. F is symmetric, zero on pure bins, strictly increasing over the
low half. Mixed low and mixed high coordinates cannot coexist in an optimum:
transfer a unit from the low one to the high one and both costs decrease.
Global complementation preserves the score and the order of squared tie-breaks.
In a low orientation, the total of all non-full coordinates is <m: otherwise
pick a positive one, make it full, and componentwise trim the others to
preserve mass. This strictly improves cost. Therefore r=floor(a/m) full bins.

For the single-exception shape it suffices to prove this precise discrete law:
δ_i=F(i+1)-F(i), i<j≤ℓ and ℓ+1≤m/2, δ_j≤δ_i ⇒ δ_ℓ≤δ_j.
Writing g(x)=x(m-x), on 0<x<m/2 the second derivative is
p*g(x)^(p-2)*[(p-1)m²-(4p-2)g(x)].
The bracket is decreasing; the prefactor is positive. MVT on the three
unit intervals gives ordered samples u<v<w with derivatives δ_i, δ_j, δ_ℓ
(the equal-index case is trivial). Another MVT on F' between u and v
finds a nonpositive second derivative. The bracket makes every later
second derivative nonpositive; MVT again comparing v and w proves the law.
This works for p=1 too, and the unit intervals starting at zero have their
MVT samples strictly inside; the pinned native rpow derivative rule handles
F at endpoints. No numerical differentiation is used.

Choose a largest low quota z. If two *other* quotas x and y satisfy x+2≤y≤z,
then inward transfer x→x+1,y→y-1 cannot reduce cost, so
δ_x≥δ_(y-1). By the propagation law δ_z≤δ_(y-1), when z+1≤m/2.
When z=floor(m/2), use F(z+1)≤F(z) and strict low monotonicity instead.
Consequently transfer y→y-1,z→z+1 gives a feasible full-domain vector,
does not increase cost, but strictly increases the tie-break by 2(z-y+1),
contradiction. All low quotas other than one maximum thus differ by at most one.
Taking the minimum among them as d gives the formula exactly.
Conversely every feasible candidate tuple is realized by the listed bins,
and complementary rows are realized by complementing all bins.

Use the previously verified native complete-part edge formula and quota
map to turn both bounds into exact graph theorems. Any bipartite subgraph
has no more induced edges in each part. Raising nonnegative counts to p
preserves inequalities, then taking the 1/p norm is strictly monotone.
For positive-score extremizers, independently permute each shore so that a
missing cross edge lies in a mixed part of a minimizing complete-graph partition.
Every complete graph part count stays the same, and that actual part has
strictly fewer edges; therefore every p>0 gives a strictly smaller score.
This excludes every noncomplete positive extremizer.

## Verification
Seven new Lean modules (including fresh independent consumer). The independent
audit lists 31 declarations, all within standard Lean axioms propext,
Classical.choice, Quot.sound, including actual native graph controls for p=3 and
noninteger p=3/2, six ordinary kernel-decide integer assertions (including invalid
mass and an incorrect nonminimal cost), and the original norm and extremizer
statements. No sorry, admit, custom axiom, native_decide or external checker.
No prior proof rebuilt or changed. The separate bounded exact BigInt DP
control checks 37,800 rows for p∈{1,3,4,5,6,7}, k=1..8,m=1..18,
392,112 transitions, zero discrepancies; omitting the exceptional bin actually
fails at p=1,k=3,m=4,a=6 (4 vs 6). This computation is not a proof dependency.
