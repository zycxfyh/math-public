# Local Gallai conditions and longest-path transversals

[Original problem](https://problems.talksofrecord.com/problem/gallai-family-status-of-p5-free-graphs/).

For a nonisolated vertex with independent non-neighborhood, the native `SimpleGraph.Walk` formulation gives a common vertex of every longest path (the vertex itself or all its neighbors). A K4-free triangle with the stated two-attachment hypothesis supplies a sufficient condition. More generally a finite deletion set retaining the vertex and a neighbor and hitting every edge between its non-neighbors yields a transversal of size at most `C.card + 1`. Native longest paths and support-list longest paths are proved equivalent. The Fin6 and Fin4 examples are audited. This is not a proof of the original unrestricted connected P5-free Gallai question.

[Lead proof](OPL179Deletion.lean) · [Native qualification](NATIVE-PUBLIC-VERIFICATION.json). The exact source-only closure contains 7 successful Lean source modules; 31 catalogued declarations were previously native-audited, with standard axiom subsets and zero sorry. Historical qualification is not a claim that public clean replay has already run. Genuine rejected negative controls are not included in the successful source roster.

## Attribution notice

Independently authored Lean proofs using pinned Mathlib APIs. Original OPL-000179, [Cerioli–Lima](https://doi.org/10.1016/j.dam.2019.03.022), [Lima–Nikabadi](https://arxiv.org/abs/2409.07366) and [de Lima–Nikabadi–Rzążewski](https://arxiv.org/abs/2510.17312v2) are credited as prior work; no third-party source, paper text or dataset is reproduced. No priority claim.
