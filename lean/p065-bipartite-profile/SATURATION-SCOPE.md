# Exact saturated balanced bipartite partition profile, phase and logarithmic algorithm

Increment on the 27 already verified P065 Lean source modules. The original problem is
Li, Li, Wang, Wang, arXiv:2612.40887v1, Problem 1.5,
https://arxiv.org/html/2612.40887v1. Their Theorem 1.7 reduces the general triangle-free
extremum to complete bipartite graphs for sufficiently large fixed real p depending on
k and sufficiently large n; their Theorem 1.6 handles infinity norm. Wu,
arXiv:2610.25902v1, https://arxiv.org/html/2610.25902v1, supplies the exact bisection
(k=2) profile and general triangle-free bisection results at sufficiently large n.
Here the new exact regime concerns **bipartite graphs with many parts** (k can grow as m,
where n=km). No general triangle-free or infinity-norm solution, no priority claim.

## Exact statement
m≥2, k≥1, finite real p≥1. Let F(x)=[x(m−x)]^p, w=F(1), h=floor(m/2),
t=m−h=ceil(m/2). Write C for the previous exact powered bipartite extremum
maximumValue p k m, so the original ell_p-norm maximum is C^(1/p).
When k≥m−2 (a sufficient, not necessarily earliest threshold):
 C = max_{0≤b<m} min(b*w,F(b)).
Thus this quantity is independent of k in that range. It equals the pure-single-bin
ceiling F(h) iff F(h)≤t*w. The latter condition also suffices to attain F(h) for
**every** k≥1, whether saturated or not. For m≥4, the exact saturated ceiling phase
is p≤log(t)/log(g(h)/g(1)), g(x)=x(m−x), including equality; denominator positive.
m=2,3 always attain the ceiling. For m=1 the earlier graph objective is zero.
This is an exact phase for hitting the ceiling in the many-parts regime, not a
claim to classify every maximizing shore or every nonsaturated k.

For positive integer p the actual native executable saturatedFast returns precisely C.
If in the ceiling phase, return F(h). Otherwise the comparison b*w≤F(b) is true
at h and false at m, with a unique monotone true-to-false bracket; binary search
gives a last true index T. The maximum is the larger of the adjacent scores at
T,T+1 (the m endpoint contributes 0 and is harmless). The executable counts midpoint
tests: if hi−lo≤2^d, at most d tests. Thus O(log m) arithmetic/comparison evaluations,
with cost of powers/comparison depending on bit widths and p. The mathematical
formula for arbitrary real p is finite comparison only, not an executable exact
arbitrary-real comparator. The independent consumer theorem saturated_fast_original_norm
connects the algorithm's root to the **actual finite SimpleGraph** balanced-partition
norm, with an upper bound for every bipartite graph and a complete bipartite witness
attaining it.

## Proof
The ratio rho(x)=F(x)/x=x^(p−1)(m−x)^p on x>0 has derivative a positive factor
x^(p−2)(m−x)^(p−1) times [(p−1)m−(2p−1)x]. The bracket is decreasing.
On [1,h] rho(x) cannot be below both endpoints: otherwise the mean value theorem
finds an earlier negative derivative and a later positive derivative, contradiction.
Thus every low integer quota costs at least its mass times min(w,F(h)/h).
This also covers h=1 and x=0.

If w≤F(h)/h (unit-rate branch), write shore a=rm+b, 0<b<m. The previous proved
normal form gives low-orientation capacities k−r and r+1 in the two orientations;
their sum is k+1≥m−1. If both are insufficient to fit b and m−b unit quotas,
their sum is at most (b−1)+(m−b−1)=m−2, contradiction. Thus one direction
realizes all its residual via unit quotas (with full and zero bins), of cost b*w
or (m−b)*w. A pure-plus-one residual assignment always has cost F(b)=F(m−b).
This gives the stated universal upper bound. Pure shore with b=0 costs zero.
To prove lower bound, pick a=b<m at a maximizing residue (b>0 because w>0).
Every original-orientation low candidate has residual b and unit lower rate w;
in the complementary orientation there are k−1 full bins and a single residual
m−b (if that residual is too high, there is no such low candidate), with
cost F(b). Therefore every candidate costs at least min(b*w,F(b)). We do not
need to fit b unit bins in this lower-bound argument.

If F(h)/h ≤ w (central-rate branch), choose a=h. The same small-shore argument
using rate F(h)/h proves score≥F(h), which matches the pure-single upper bound.
Thus every number of parts has maximum F(h) in this branch. The scalar saturated
formula gives the same because h*w≥F(h) and F(b)≤F(h). These branches are exhaustive,
so no unit-rate assumption is needed in the final theorem. The incorrect universal
unit-rate condition is explicitly rejected by the native m=4,p=2 negative control.

F(b)=F(h) exactly at h or t, by strict low-half monotonicity and symmetry.
For the saturated scalar max to equal F(h), one of these residues must have
b*w≥F(h); equivalently t*w≥F(h). This condition works for all k even in the
nonsaturated case: if not in central-rate branch, choose small shore b=t in
the unit-rate lower bound. Logarithms give the exponent threshold.

On the high half b≥h, F(b) is nonincreasing and b*w increasing. For the unit
branch, comparing the last true and next false residue bounds every other
score. In the ceiling branch the explicit value needs no search. The recursion
maintains true lower and false upper, halves the bracket width (rounding up),
and the independent step theorem bounds the number of midpoint tests.

## Explicit finite asymptotic estimate
For p≥2 and k≥m−2, let q=2(floor sqrt(m)+1), m≥64. Then 0<q≤m/2 and q²≥2m.
For b=m−q≥m/2 we have b*q²≥(m−1)² and g(b)=b*q≥m−1, by (b−1)(q−1)≥0.
Hence (g(b)/g(1))^p ≥ (g(b)/g(1))² ≥ b, and F(b)≥b*w. Therefore
 (m−q)*w ≤ C ≤ (m−1)*w.
The native uniform explicit epsilon theorem says for integer D≥1 and m≥64D²,
 1−1/D ≤ C/((m−1)*w) ≤ 1.
Thus the normalized powered value tends to 1 in the stated many-parts regime;
for fixed p≥2 the original norm is asymptotic to m^(1+1/p). The explicit finite
epsilon theorem is kernel-proved, not an unproved continuous approximation.
This does NOT concern fixed k, large m; the separate fixed-k3 continuous
high-power research is not included.

## Verification
Eight new Lean modules (seven mathematical/algorithm modules and one independent
fresh consumer), exact Lean 4.35.0 + Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679,
old 27 source/object hashes unchanged. Fresh 39 axiom reports all standard
propext / Classical.choice / Quot.sound or subsets. Tests include a new exact
noninteger p=3/2 native saturation instance, the p=2,m=4 failed unit-rate condition
and actual ceiling16 despite that failure, concrete finite epsilon bound, p=3,
m=12 integer output11979 and actual binary search (9,2), p=2,m=26 output12500
and actual bracket(20,4), p=2,m=10 output486, prior-to-sufficient threshold negative
k=7,m=10. Ordinary kernel proofs consume the proved exact algorithm equivalence;
separate #eval executions are auxiliary and not used as proof oracles.
The independent new BigInt DP control checks 392 saturated instances for
p=2..5,m=2..26,5,754,140 transitions,0 discrepancies (582ms hosted).
The originally predeclared unit-rate test excluded p=2,m=4, but the independent
whole domain included actual m4p2 profiles and they also matched the formula.
Observed earliest thresholds vary; the proof claims only sufficient threshold.
No sorry, admit, custom axiom, native_decide or external checker.
