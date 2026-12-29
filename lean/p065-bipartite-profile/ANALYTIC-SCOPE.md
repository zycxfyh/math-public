# Exact closed bipartite tripartition extremizers and the part-number gap

Increment on the previously verified P065 nine-module exact candidate
profile, at the identical Lean 4.35.0 + Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 pin.

Original problem: Li, Li, Wang, Wang, [arXiv:2612.40887v1,
Problem 1.5](https://arxiv.org/html/2612.40887v1), their balanced
partition ell_p objective. Prior: Wu [arXiv:2610.25902v1](https://arxiv.org/html/2610.25902v1),
exact bisection results (k=2, distinct scope). Li et al. Theorem 1.6
is the infinity-norm result, and Theorem 1.7 the sufficiently-large-p
reduction for general triangle-free graphs. This work is only the
bipartite graph class, squared ell_2 cost, not general triangle-free
graphs or arbitrary p. No priority claim. All sizes are finite exact
integer statements, not asymptotic results.

## Main results

Write B_k(m) for the **squared** maximum, over bipartite graphs with
k*m vertices, of the minimum over balanced k-partitions of
sum_i e(G[A_i])^2. This is the square of the paper's B_{k,2}(k*m)
because complete bipartite graphs realize the bipartite maximum.
For all m>0:

- If m=2u, B_3(m)=u^4, u>0.
- If m=2u+1 and 0<=u<=10, B_3(m)=[u(u+1)]^2.
- If m=2u+1 and u>=11, B_3(m)=[u(u+1)]^2-4(u-1).

Thus the odd-size transition is at m=23: m=21 gives 12100,
m=23 gives 17384.

For every m>=2, every bipartite graph attaining this extremum is a
complete bipartite graph on its actual two shores. The complete list of
maximizing *ordered* left shore sizes a (the right shore is 3m-a) is:
- m=2u, u=1,2: {u,3u,5u}; u>=3: {3u}.
- m=2u+1, u=1: {1,2,4,5,7,8}; 2<=u<=10: {u+1,5u+2};
  u>=11: {3u+1,3u+2}. The threeShores formula for u=0 is
  {0,1,2,3}; m=1 has zero objective, and the 'every extremizer
  complete' theorem correctly excludes that case.
The size list does not assert distinct isomorphism classes under swapping
the shores.

For all 1<=k<=l at the same part size m>0, B_l(m)<=B_k(m).
For every k>=4 and m>0, the exact comparison with tripartition is:
B_k(m)<B_3(m) iff m=6 or m>=8;
B_k(m)=B_3(m) iff m<=5 or m=7.

The native graph terminal theorems are
SparsePartition.tripartition_closed_maximum and
SparsePartition.tripartition_extremizer_iff, with the exact original
SimpleGraph induced unordered edge-cardinality cost. The explicitly
computed all-k profile from the base remains the original graph theorem;
SparsePartition.extremizer_complete applies to any k,m when the maximum
is strictly positive. No claim that a general triangle-free graph is
extremal precisely when it is complete bipartite.

## Proof

Reuse the already native-proved exact candidate decomposition
(source archive SHA256 5d2103cc8ac4a2428791faaa0826ce43525da977553cf1c3938514de837e7200;
full proof archive SHA256 e00e4a6f0ef9ce94b2d30e83214adeda14ae77c848a49a44e8846c398b937974).
Let f_m(x)=x^2(m-x)^2. A pure-plus-one-part witness bounds every
minimum by f_m(a mod m).

For even m=2u, this is at most u^4, with strict inequality away
from residual u. At a=3u, the exact low-orientation normalization has
one full bin and two remaining quotas x+y=u, so
f_{2u}(x)+f_{2u}(y)=u^4+2(xy)^2. Equality is achieved. For u>=3,
three low quotas splitting u approximately equally give smaller cost
than u^4. Write u=3v+s, s=0,1,2, v>=1. The respective deficits
are 6v^4, 6v^4+8v^3, and 6v^4+16v^3+12v²-2, all strictly positive.
Whenever k>=4, the two orientations' residual capacities sum to k+1,
so at least one admits the three-low-bin construction. For k=3 and
outer critical shore capacities, one orientation admits that same
construction, excluding all a except 3u.

For odd m=2u+1, set H=f_m(u)-4(u-1). For u>=11 the pure witness
is strictly below H except at residual b=u,u+1, since the product
x(m-x) falls by at least 2 elsewhere. At a=3u+1, normalization gives
one full bin and two quotas whose total is u or u+1 in the two
orientations. For x+y=u,
f_m(x)+f_m(y)-f_m(u)=2xy(xy-u-1).
If xy=0 the desired bound is immediate; otherwise xy>=u-1>=2,
by (x-1)(y-1)>=0. Adding 4(u-1) factors the gap into
2(xy-(u-1))(xy-2)>=0. The choice (1,u-1) attains H. For x+y=u+1
the difference from f_m(u) is 2xy(xy+u)>=0. Thus the central shore
and its complement have exact cost H.

For the upper bound at the critical residual, two available low bins
can realize (1,u-1) at cost H. If these are unavailable the complementary
orientation has three low bins summing to u+1. Writing u+1=3v+s,
v>=4, s=0,1,2, the deficits of the balanced triple from H in terms
of t=v-4>=0 are respectively:
6t^4+72t^3+294t²+420t+56;
6t^4+80t^3+366t²+612t+180;
6t^4+88t^3+450t²+880t+412.
Every coefficient is nonnegative and the constant is positive.
Deleting one unit of low quota gives a three-way split for residual
u with no larger cost. This excludes the outer critical shore sizes
in tripartition and proves strict inequality for k>=4.

The small exceptional even/odd shore lists and odd u<=10 maxima use
ordinary Lean kernel decide on the exact, previously proved O(m)
candidate formula, not independent graph enumeration or external
proof oracles.

To classify all bipartite extremizers, take an optimal partition of
the complete bipartite graph with positive score. Some part has vertices
in both shores. If a cross edge is absent in the actual graph,
independently permute the two shores to put that missing pair into
this mixed part. All parts preserve size and complete graph edge
counts; every actual edge count is no greater, and the selected part
has strictly fewer unordered edges. The squared objective therefore
strictly decreases. The proof uses native graph edgeSet strict
inclusion and exact fiber permutation equivalences.

For part-number monotonicity, any shore size on (k+1)m vertices can
reserve a pure part of size m on a shore and then use the k-part
optimum on the remainder. Thus B_{k+1}<=B_k. For odd m=9,11,...,21,
the seven exact k=4 profiles equal f_m(u)-4(u-1), via ordinary
kernel evaluation of the proven formula. The strict gap propagates
to all k>=4. For m=2,3,4,5,7, the all-k lower certificates use the
small-shore (a,w) pairs (1,1),(2,4),(2,8),(3,16),(4,36).
On the low half f_m(x)>=w*x, so low-orientation costs are at least
w*a>=B_3; the complementary orientation has exactly one residual
bin of size m-a, cost f_m(m-a)>=B_3. With monotonicity this proves
equality for arbitrary k>=3, not just a finite observed range.
m=1 has zero cost.

## Verification

11 new native Lean modules, no change or rebuild of the nine prior
source or verified proof objects. 37 new independently imported
axiom reports, all within propext, Classical.choice, Quot.sound.
The native fresh import verifies a concrete K_{9,9} with exactly
one removed cross edge admits a balanced tripartition with cost
strictly below 81; checks odd parity/threshold 21/23, excluded
outer shore a=12 at m=23 and both actual maximizing central shores,
and all-k comparisons for sizes 7 and 9. No sorry/admit,
native_decide, custom axiom, proof search oracle or external checker.
