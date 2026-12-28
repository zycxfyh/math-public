# Higher-connectivity lower-bound families for total clique isolation

Given a finite simple graph, a total k-clique isolating set is a
vertex set whose induced graph has no isolated vertex and whose
closed-neighborhood complement contains no k-clique. Write iota_t
for the least cardinality of such a set.

Use q constituents, each with t core connector vertices, s support
vertices, and k private vertices. All connectors form a global clique;
supports and private vertices form a clique within each constituent,
and the t*s edges between its connectors and supports are present.
There are no other edges. The graph has order n=q(k+s+t).

Each constituent needs a selected support/private vertex to remove
its private k-clique. That selected vertex must have a selected
neighbor in its own constituent. This gives the lower bound 2q,
and one connector plus one support from every block realizes it.

## Exact connected families

The native graph proof establishes the following families for k>=3.

- Vertex connectivity l>=2: take s=t=l and q>=2, obtaining exact
  l-connectivity and iota_t=2q on n=q(k+2l).
- Edge connectivity l>=2: use t=1,s=l and q>=l+1, obtaining exact
  l-edge-connectivity and iota_t=2q on n=q(k+l+1). Alternatively,
  t=l,s=1 works for 2<=l<=k and q>=2. The capacity theorem
  assumes q>=2, t,s,l>0 and l+1<=qt, l+1<=k+s, l<=st;
  the bridge cut bounds edge connectivity above by st.
- Square edge connectivity l=a^2 with a>=2, q>=a+1 and
  k+a>=a^2+1: s=t=a yields exact edge connectivity and iota_t=2q
  on n=q(k+2a). This denominator is optimal under the model's
  bridge-product capacity constraint.
- For l>=2, 2k<=l+2, q>=2 and 2q>=l+1, take t=2,s=l+1-k.
  The construction has exact l-edge-connectivity and iota_t=2q
  on n=q(l+3). The denominator is optimal within the specified
  block-capacity model.

Exact vertex and edge cuts and the degree bound show the stated
connectivity values, not merely lower connectivity estimates.
The numerical sample controls give (k,l,n,iota_t) =
(3,2,14,4), (3,2,12,4), (3,4,21,6), (3,6,36,8).

These exact unbounded-order families provide lower bounds for the
maximal isolation number in the respective graph classes. They do
not prove sharp universal upper bounds for all such graphs.

## Sources and prior work

Wei Xiao and Gang Zhang, [On graphs with maximum total k-clique isolation number](https://arxiv.org/html/2612.41321v1#S4.Thmtheorem2)
(24 December 2026), Problem 4.2 asks for sharp upper bounds with
prescribed connectivity. Their Theorem 1.2 and Lemma 2.2 include
the prior s=t=1 constituent case.

Y. Cao, X. An and B. Wu, [Total isolation of k-cliques in a graph](https://doi.org/10.1016/j.disc.2025.114689)
(Discrete Mathematics 348 (2025), 114689) establish the general
connected-graph bound 2n/(k+2) for k>=3 and n>=k+2. Ning Zhang,
Meiqin Wang and Min Xu, [Graphs with total k-clique isolation number equal to 2n/(k+2)](https://arxiv.org/abs/2612.37290v1),
also characterize extremal connected graphs. The families above
extend this constituent mechanism with parameterized higher
vertex/edge connectivity and exact mathematical controls.

## Formal proof

[Native semantics](../../lean/p076-connected-isolation/NativeAnswer.lean),
[vertex/edge exact families](../../lean/p076-connected-isolation/ConnectedExtremal.lean),
[square family](../../lean/p076-connected-isolation/OptimizedFamily.lean),
[large-connectivity family](../../lean/p076-connected-isolation/LargeConnectivity.lean),
[replay](../../lean/p076-connected-isolation/README.md) and
[verification](../../lean/p076-connected-isolation/VERIFICATION.md)
(Lean 4.38.0-rc2, source version 2026-12-28).


## Exact parameter formulas and heterogeneous optimization

The native exact theorem now covers every uniform family with q≥2
and positive connector count t, support count s, and private clique
size k. Its order is q(t+s+k), its total k-clique isolation is 2q,
and the actual edge and vertex thresholds are exactly

    lambda = min(ts, k+s-1, qt-1+s, t(qt-t)),
    kappa = min(t,s).

This is an equivalence for the native graph deletion predicates, not
only a sufficient inequality.

For a heterogeneous family, let q≥2, connector and support counts
t_i,s_i positive, private sizes k_i≥r≥1, and T=sum_i t_i.
The order is sum_i(t_i+s_i+k_i), total r-clique isolation is 2q,
and the exact formulas are

    lambda = min_i min(t_i*s_i, k_i+s_i-1, T-1+s_i, t_i*(T-t_i)),
    kappa = min_i min(t_i,s_i).

For q,m≥2 and edge threshold l=(q-1)m^2+1, restricting to positive
connectors/supports and private sizes at least three, the formal
minima of the orders of actual edge-qualified graphs in the two
explicit families are

    heterogeneous: q(l+m+1)+1,
    uniform:       q(l+m+2).

In particular, heterogeneity saves exactly q−1 vertices. The
heterogeneous attaining graph takes q−1 connector groups of size m
and one of size m+1, with s_i=l−2 and k_i=3. Its actual edge and vertex
connectivities are l and m and its total 3-clique isolation is 2q.
For q=m=2 the respective least orders are 17 and 18; the 17-vertex
graph has edge connectivity 5 (not 6), vertex connectivity 2 (not 3),
and isolation 4. These are exact optima within the stated explicit
families; the original problem's universal sharp upper bound on all
graphs is not established.

- [Exact uniform native theorem](../../lean/p076-connected-isolation/ExactIndependentAudit.lean)
- [Native heterogeneous formulas and attaining minimum](../../lean/p076-connected-isolation/VariableActualOptimum.lean)
- [Native uniform minimum](../../lean/p076-connected-isolation/UniformActualOptimum.lean)
- [Two actual least orders and q−1 saving](../../lean/p076-connected-isolation/VariableIndependentAudit.lean)
- [Updated 23-module replay](../../lean/p076-connected-isolation/README.md)
  and [verification](../../lean/p076-connected-isolation/VERIFICATION.md).

The ten previous proof sources are unchanged, with five new uniform
and eight new heterogeneous/optimization source modules under the
same pinned Lean 4.38.0-rc2 and Mathlib revision.

## Technical preprint

[Version 0.1, 29 December 2026](v0.1/VERSION.md) -- [five-page AMS PDF](v0.1/paper.pdf), [LaTeX](v0.1/paper.tex), [alternate Typst](v0.1/paper.typ), [references](v0.1/references.bib).

## General heterogeneous minimum for large edge thresholds

For q >= 2, clique size r >= 2 and edge threshold l >= 2r-2, require positive connectors t_i and supports s_i and private sizes k_i >= r. Let

    T* = min {T >= q : floor(T/q)*(T-floor(T/q)) >= l},
    M  = max(T*, 2q, r).

The least order among actual edge-qualified graphs in this explicit heterogeneous family is exactly q(l+1)+M. It is attained by balanced connector sizes floor(M/q) or its successor, summing to M, with all s_i=l+1-r and k_i=r. The actual edge connectivity is l, vertex connectivity min(floor(M/q),l+1-r), and native total r-clique isolation is 2q. The proof does not assert uniqueness of the attaining connector total.

For q=3,r=2,l=2 the native least order is 15, and order 14 is excluded. The proof also checks q=5,r=3,l=4 (order 35), q=2,r=10,l=18 (order 48), and the earlier 17-vertex special case. For q=2,r=5,l=2, extrapolating the formula would give 11; the formal negative control excludes 11, illustrating why the threshold restriction matters. The general Problem 4.2 remains open.

- [Native original family minimum](../../lean/p076-connected-isolation/GeneralVariableIndependentAudit.lean)
- [Attaining graph and lower bound](../../lean/p076-connected-isolation/GeneralVariableOptimum.lean)
- [Balanced connector capacity](../../lean/p076-connected-isolation/BalancedConnectorCapacity.lean)
- [Combined 27-module replay](../../lean/p076-connected-isolation/README.md) and [verification](../../lean/p076-connected-isolation/VERIFICATION.md).

The technical preprint v0.1 predates this extension and retains its original scope. The expanded [version 0.2](v0.2/VERSION.md) covers the general large-edge-threshold theorem: [seven-page AMS PDF](v0.2/paper.pdf), [LaTeX](v0.2/paper.tex), [alternate Typst](v0.2/paper.typ), [references](v0.2/references.bib).

## Low-edge parameter minima and fixed-total balancing

At fixed feasible connector total T and positive local connector size t, the exact minimum support/private size is

    r + max(1, l+1-r, l+1-T, ceil(l/t)).

For the constrained positive pair xy>=l, y>=d=max(1,l+1-r), let p0 be the least balanced two-part sum from connectorMinimum(2,l). The least x+y is p=p0 if d<=ceil(p0/2), otherwise p=d+ceil(l/d).

For q,r,l>=2, let a,b be the canonical attaining local connector/support pair. If l<=q*a-1+b and l<=a(q*a-a), the exact graph-family minimum is q(r+p), with a native attaining graph of isolation 2q, vertex threshold min(a,b), and edge threshold at least l (not necessarily exactly l). The gate always holds for q>=l+1; the lower bound holds without the gate. Native controls are q=3,r=5,l=2 (order 24) and q=17,r=10,l=16 (order 340).

At fixed T, a graph family is feasible exactly when q<=T and l<=floor(T/q)*(T-floor(T/q)). At l=2 or 3 the exact unrestricted and balanced minima agree, both T+qr+max(qD,q(l+1)-T), D=max(1,l+1-r,l+1-T). At q=2,r=4,l=4,T=6 the exact fixed-total minimum is 17 and the balanced minimum is 18; the witness has connectors (2,4), supports (2,1), privates (4,4), edge connectivity 4, vertex connectivity 1, and isolation 4. At T<4 there is no feasible graph, at T=4 both minima equal 16, at T=5 both equal 17. The unrestricted-over-T global minimum for these parameters is 16, so this does not show a global balancing failure.

- [Local exact minima](../../lean/p076-connected-isolation/LocalHyperbolaOptimum.lean) and [many-block gate](../../lean/p076-connected-isolation/AbundantBlockMinimum.lean)
- [Fixed-total small thresholds](../../lean/p076-connected-isolation/FixedTotalSmallEdge.lean) and [strict fixed-total counterexample](../../lean/p076-connected-isolation/FixedTotalBalanceCounter.lean)
- [Independent final native audit](../../lean/p076-connected-isolation/LowEdgeIndependentAudit.lean), [32-module replay](../../lean/p076-connected-isolation/README.md) and [verification](../../lean/p076-connected-isolation/VERIFICATION.md).

Version 0.2 of the paper predates this extension and retains its original documented scope. The expanded [version 0.3](v0.3/VERSION.md) covers the low-edge family and fixed-total extension: [nine-page AMS PDF](v0.3/paper.pdf), [LaTeX](v0.3/paper.tex), [alternate Typst](v0.3/paper.typ), [references](v0.3/references.bib). Neither the general low-edge family minimum without the gate nor universal Problem 4.2 is claimed.
