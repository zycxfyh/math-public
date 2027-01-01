# A kernel-checked six-longest-path counterexample on 192 vertices

[Original problem OPL-000181](https://problems.talksofrecord.com/problem/common-vertex-among-k-longest-paths/) · [Ivan Agarsky, *Six longest paths with empty intersection*, arXiv:2612.39454v1, 23 December 2026](https://arxiv.org/abs/2612.39454v1).

A concrete connected finite SimpleGraph with 192 vertices and 200 edges has longest simple paths of length 138 edges. Every family of at most five longest paths has a common vertex; six specified longest paths have empty common intersection. Its minimum empty-intersection witness size is 6. This independently formalizes a reweighted Agarsky construction and refutes only the k=6 part of OPL-000181, previously refuted by Agarsky. No claim about the total number of longest paths, the minimum graph order, first discovery, or k=3,4,5.

The 18-vertex, 26-edge core and six designated routes are from Agarsky. The positive integer weights used here were derived independently; they total 124 core edges after subdivision, with arms of 18, 32 and 26 edges. Consequently the expanded graph has 192 vertices and 200 edges. Agarsky's Appendix B already reports an earlier 192-vertex example with 25 longest paths; his main result gives a 342-vertex example with exactly six longest paths. We do not assert that our weight assignment is the same as the reported earlier graph, or that there are exactly six maximizers in ours.

Related work: Henry Chan Jung, *A Smaller Graph with μ = 6 on Agarsky's Core* (25 December 2026, version 1.0.1, [DOI](https://doi.org/10.5281/zenodo.25628243), [research record](https://www.transoperability.com/research/1290/)), reports 282- and 279-vertex examples with μ=6 by uniformly shortening the three arms while retaining the weights of Agarsky's 342-vertex construction. This is a different weighting regime, and is not a claim of the smallest possible graph order.

The proof works on the literal weighted core, verifies local prefix certificates for the three arm attachments, transports every actual simple expanded path to its weighted upper bound, and lifts six specified routes back to native Mathlib `SimpleGraph.Walk` paths. A native connectedness proof and the exact edge-set cardinality complete the graph statement. The six selected paths cannot represent duplicate unoriented supports: otherwise deleting a duplicate would preserve empty intersection in a family of at most five, contrary to the bound.

[Lead native theorem](OPL181ExpandedNativeTerminal.lean) · [Native Walk bridge](OPL181ExpandedNativeWalk.lean) · [Concrete path upper bound](OPL181ExpandedPathUpper.lean) · [Qualification](NATIVE-PUBLIC-VERIFICATION.json). The source-only dependency closure has 146 successful modules, including the terminal audit; the 16 terminal catalogued declarations have only the standard three Lean axioms and no `sorry`. Two genuine false controls are stored as text and excluded from successful replay. Public clean replay is a separate protected CI step.

## Uniform pendant extension

The same verified graph has three selected tips. For every nonnegative integer $t$, attach a path of $t$ edges to each tip, with no other new incidences. The resulting finite connected graph $G_t$ satisfies

$$
|V(G_t)|=192+3t,\quad |E(G_t)|=200+3t,\quad
L(G_t)=138+2t,\quad \mu(G_t)=6.
$$

Here $L$ counts edges in a longest simple path, and $\mu$ is the minimum size of a family of longest paths whose vertex sets have empty intersection. This includes $t=0$. The maximum length is attained by native Mathlib paths; every family of at most five longest paths shares a vertex, and six explicit lifted paths have empty intersection. The theorem is symbolic in $t$, with no enumeration of paths for each parameter.

This uses a general pendant-extension argument. Every simple expanded path has a contiguous old-graph segment, with at most two arm tails. In the equality case for the two-arm upper bound, the old segment is longest. A common vertex on a newly attached arm forces its old attachment into every old projection, so the six-path empty-intersection certificate survives. Explicit full lifts establish attainment. The Lean theorem is [`OPL181.pendant_native_counterexample`](OPL181PendantTerminal.lean).

Infinite families with $\mu=6$ were already established by Agarsky's [Theorem 4](https://arxiv.org/html/2612.39454v1), using uniform subdivision of every edge. His Appendix B inequalities for the original fixed weights also remain valid after uniformly lengthening the three arms and raising the common path length by twice the increment. Jung's [related work](https://www.transoperability.com/research/1290/) studies uniform arm shortening on those original weights. We therefore claim neither the first infinite family nor novelty of arm variation. The contribution here is the exact kernel-checked pendant extension and its application to our independently derived 192-vertex weighting, with no claim about minimum graph order, the number of maximizers, or the cases $k=3,4,5$.

The existing concrete theorem is preserved. The source-only extension adds 13 accepted source modules, including the final audit. The additional 29 named declarations use only subsets of Lean's standard axioms, with zero `sorry`. Six positive checks and two false controls were tested; the latter are stored as text, excluded from successful replay.

## Attribution notice

Credits [Ivan Agarsky](https://arxiv.org/abs/2612.39454v1) for the published graph topology, six designated routes, prior k=6 result and earlier 192-vertex example. The reweighting, exact native graph and proof development are independently authored; [Henry Chan Jung's related arm-shortening work](https://doi.org/10.5281/zenodo.25628243) is credited. Papers and third-party proof repositories are linked, not redistributed. No claim of minimal graph order, exact total number of longest paths or priority. Agarsky's prior uniform edge-subdivision family (Theorem 4) and his Appendix B inequalities for equal arm lengthening are also credited.
