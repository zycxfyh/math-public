# Exact squared ell-two balanced partitions of bipartite graphs

Original motivation: Jiaao Li, Xinyuan Li, Yan Wang, and Zhouningxin Wang,
[Find more sparse subsets and balanced partitions in triangle-free graphs,
arXiv:2612.40887v1 (24 December 2026)](https://arxiv.org/html/2612.40887v1#S1.Thmtheorem5),
Problem 1.5, and their quantity B_{k,p}(n) immediately before Theorem 1.7.
Their Theorem 1.6 establishes the infinity-norm case, and Theorem 1.7 reduces the general triangle-free extremal value to the complete bipartite quantity for sufficiently large fixed p (depending on k) and sufficiently large n. It does not give the finite p=2, k>=3 general triangle-free answer.

Prior bisection result: Shufei Wu, [Exact extremizers for ell_p-judicious bisections of triangle-free graphs,
arXiv:2610.25902v1 (19 October 2026)](https://arxiv.org/html/2610.25902v1).
Proposition 2.1 covers the p in [1,2] sufficiently-large bisection upper bound; Theorem 1.1 resolves fixed p>2 sufficiently large bisections via an explicit integer objective. The present result supplies a different exact all-order, all-k discrete normalization for squared ell_2 on the bipartite graph class. No priority claim is made. Neither the unrestricted triangle-free problem nor the general p problem is resolved here.

## Exact theorem

For integers k,m>0 and a in [0,km], let G=K_{a,km-a}. A balanced k-partition is a map from the vertices to Fin k, each fiber of size m. We minimize the squared objective sum_i e(G[A_i])^2, not a floating-point norm. The square root of the integer optimum is the ell_2 norm. The graph proof uses actual Mathlib SimpleGraph.completeBipartiteGraph, its native induced edge sets with unordered Sym2 edges, and their ncard; no abstract graph oracle.

Write f_m(x)=x^2(m-x)^2, r=floor(a/m), t=k-r-1 and b=a-rm. One orientation has r full bins m, one exceptional low quota z, and t residual quotas of d or d+1 (exactly e copies of d+1). For each 0<=z<=floor(m/2), t>0 determines d=floor((b-z)/t), e=(b-z) mod t; for t=0 require d=e=0. Keep only feasible rows: a=rm+z+td+e, z+td+e<m, 2z<=m, 2d<=m, and when e>0 also 2(d+1)<=m. Their cost is f_m(z)+(t-e)f_m(d)+e f_m(d+1). Pure a=km has cost 0. Evaluate both a and km-a. The minimum of these candidate values is exactly the original partition minimum. The native proven candidate length bound is 2(floor(m/2)+2), with arithmetic-operation complexity O(m) per shore size, O(km^2) for the executable maximum over a=0,...,km; no bit-complexity or measured performance claim. Every candidate is feasible and some lexicographically optimal partition lies among them.

### Proof outline

1. A balanced graph partition determines counts x_i from its left shore; the native induced unordered edges are in bijection with pairs of selected left/right vertices, so e_i=x_i(m-x_i). Conversely every feasible quota map is realized by finite sigma-fiber equivalences on the shores, hence an actual balanced graph partition.
2. Choose a minimum score allocation and break ties by maximizing sum x_i^2. If positive low x_i and incomplete high x_j coexist, shifting one unit from low to high strictly decreases both costs. Complementation preserves score and the tie order, giving a low orientation.
3. If low quota total is at least m, fill one positive low bin to m and trim the others to preserve the sum (finite bounded trimming lemma). The cost strictly decreases. Thus the number of full bins is floor(a/m).
4. The exact discrete second difference of the quartic is 2(m^2+1-6x(m-x)). On the low half the expression changes sign at most once. Two central quotas permit an outward exchange, lowering cost or increasing the tie score; hence at most one central quota. All other low quotas differ by at most one via a strictly beneficial inward exchange. This gives the one-exception formula.
5. Formula candidates realize actual quota allocations by disjoint sum cardinalities. The executable candidate list is proved exactly equivalent to the candidate relation. Its native min? and max? yield the original graph minimum and maximum. Edge-set inclusion shows the complete bipartite maximum is also sharp over all graphs with a specified two-shore bipartition (all subgraphs of the corresponding complete bipartite graph, covering all bipartite graphs up to relabeling of each shore).

The terminal theorem is SparsePartition.original_bipartite_maximum, with k,m>0, a<=km, graph subgraph relation and actual balanced partition; also SparsePartition.native_minimum and linear_candidate_bound. The independent import audit prints the exact terminal signatures.

### Controls

Actual ordinary kernel decide: maximumValue(3,6)=81, (4,6)=75, (5,12)=1200, (7,10)=499; minimumValue(2,9,4)=388; pure and one-part controls. In K_{4,14}, quota 1+3 has squared cost 388, strictly smaller than all-in-one 400 and equal split 392. The independent import checks the actual graph existence and lower bound 388. The invalid a>km guard was initially false because natural subtraction saturates; the explicit minimumValue range guard now correctly returns none. Incorrect optimum and invalid mass controls are ordinary kernel decide, no native_decide or external oracle.

Independent auxiliary exact integer DP comparison (not proof) covers all k<=8,m<=30 and all feasible a, with 16,980 rows and zero discrepancies. All new Lean modules were compiled by the pinned native kernel, independent import 34 axiom reports all limited to propext, Classical.choice, Quot.sound; no sorry/admit/custom axioms or native_decide. Separate external checkers have not been run.
