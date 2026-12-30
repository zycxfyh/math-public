# Cut compression and sharp terminal incidence cover cost

Actual low-row union/intersection compression preserves degree and incident cardinal information for the original cut incidence. For the specified terminal family, the sharp incidence cover cost is the sum of min(i,s) over i=1 through r; diagonal matching gives the sharp lower bound. An arbitrary subgraph of the compressed domain of maximum degree two has at most 2r incident edges. Chen, Folz and Shan Lemmas 2.4 and 2.5 already give compression and reversal in their proof; this formalizes the stated incidence bounds and sharp cover cost, not reversal of a linear-forest partition, sharp forest edge count or the full linear arboricity conjecture.

## Verification and source

[Native terminal](P060Original.lean), [exact qualification](P060-PUBLIC-VERIFICATION.json). Seven accepted Lean source modules; 20 distinct catalogued standard-three-or-subset declarations, zero sorry. Actual false negative control rejected without object. Original compiler Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. No fresh public checkout replay.

Prior and original source: Chen, Folz and Shan, arXiv:2612.40224v1, Lemmas 2.4 and 2.5 ([paper](https://arxiv.org/abs/2612.40224v1)).
