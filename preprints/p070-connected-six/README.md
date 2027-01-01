# Connected six-edge partitions of inflated bipartite cubic skeletons

**Threshold 537 verification note.** The [complete axiom projection](P070-threshold537-AXIOMS-COMPLETE.txt) restores the three wrapped records from the original native audit. The [projection addendum](P070-threshold537-AXIOMS-COMPLETE-ADDENDUM.json) binds the old and new digests and parsing rules. The original `AXIOMS.txt` and verification receipts remain unchanged; no theorem or proof was changed or re-executed.

## Uniform counterexamples from size 646

For every integer $s\ge646$ a finite simple cubic graph exists with both
3-vertex and 3-edge connectivity and no connected $s$-partition.
Use $215s$ edges when $3$ divides $s$ and $219s$ otherwise. The two
constructions share the same partition predicate. Their guards cover
residues 0, 1 and 2 from 648, 550 and 440 respectively. They miss 645,
so 646 is the first uniform tail of the combined guards. This leaves
the optimal threshold open.

See the [proof and attribution](../../lean/p070-connected-six/threshold658/MIXED.md),
[uniform theorem](../../lean/p070-connected-six/threshold658/Combined646.lean)
and [explicit partition check](../../lean/p070-connected-six/threshold658/Audit646.lean).

## Six-edge inflation result

For every finite native bipartite cubic graph S, the specified inflation of its edges using the fourteen-vertex/twenty-edge replacement plus two attachment edges admits a partition of its actual native edge set into connected six-edge subgraphs. The partition is an exact bijection from P × Fin 6 onto G.edgeSet with each induced line graph of a part connected. The proof uses finite Hall matching on the cubic incidence structure, aligns three ports at every endpoint, and groups the replacement edges by explicit local tables and edge-intersection chains. It also proves a stronger incidence-form theorem with no simple-graph or connectedness assumption.

This is the sufficient direction complementing Barát, Blázsik, Máčajová and Mazák, [arXiv:2612.40746v1, Section 6](https://arxiv.org/html/2612.40746v1#S6), Lemma 6.2. Their prior necessity is cited, not independently reproduced in this Lean development. Together these give a mathematical characterization of this precise inflation family. The replacement family has two-edge cuts, so the result is not a solution to the original general 3-edge-connected conjecture. A [later external counterexample result](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/) reports a construction for all s >= 53868; that external formalization is not replayed here. No priority claim.

[Native incidence and graph terminal](../../lean/p070-connected-six/ConnectedSixFinal.lean), [native original graph reduction](../../lean/p070-connected-six/ConnectedSixOriginal.lean), [connected line-graph partition](../../lean/p070-connected-six/ConnectedSixPartition.lean), [qualification and exact scope](../../lean/p070-connected-six/VERIFICATION.md), [replay instructions](../../lean/p070-connected-six/README.md).

- [Connected six-edge partitions of the two-terminal inflation of bipartite cubic graphs, v0.1 (PDF)](v0.1/paper.pdf); [version and sources](v0.1/VERSION.md).

## Strengthening the sufficient size threshold for the original general counterexamples

The separate [MIT derivative of the original Davis/Claude construction and Hossain/Claude Lean proof](../../lean/p070-connected-six/threshold2008/README.md) proves the uniform sufficient threshold s>=2008, improving the earlier 53868; stronger sufficient residue thresholds are 2010 (0 mod3), 1474 (1 mod3), 1742 (2 mod3). The native graph is simple cubic, 3-vertex-connected and 3-edge-connected, exactly 267s edges, and has no connected s-partition in the original definition even allowing a smaller final part. Neither a new first refutation nor an optimal threshold is asserted. This is separate from the earlier Section 6 converse on a two-edge-cut family.

[Actual native strengthened theorem](../../lean/p070-connected-six/threshold2008/Conjectures/ConnectedEdgePartitions.lean), [independent audit](../../lean/p070-connected-six/threshold2008/ThresholdAudit.lean), [exact mathematical modification and credit](../../lean/p070-connected-six/threshold2008/UPSTREAM_PROVENANCE.md).

- [Reducing the threshold for connected edge-partition counterexamples from 53868 to 2008, v0.1 (PDF)](threshold2008/v0.1/paper.pdf); [version and sources](threshold2008/v0.1/VERSION.md).

A [subsequent native strengthening](../../lean/p070-connected-six/threshold1204/README.md) reduces the uniform sufficient threshold to s>=1204, with residue-specific sufficient thresholds 1206, 1072, 938. The [actual theorem](../../lean/p070-connected-six/threshold1204/Conjectures/ConnectedEdgePartitions.lean) and [independent audit](../../lean/p070-connected-six/threshold1204/ThresholdAudit.lean) retain the original graph, exact 267s edges and no connected s-partition even allowing the smaller final part. Exact prior 2008 version still immutable; no optimality or first-refutation claim.

- [Reducing the threshold for connected edge-partition counterexamples from 53868 to 1204, v0.2 (PDF)](threshold2008/v0.2/paper.pdf); [version and sources](threshold2008/v0.2/VERSION.md).

The [subsequent threshold 936 native proof](../../lean/p070-connected-six/threshold936/README.md) gives the same original simple cubic, 3-vertex- and 3-edge-connected counterexamples with 267s edges for all s>=936; residue thresholds 804/670/938. See [actual theorem](../../lean/p070-connected-six/threshold936/Conjectures/ConnectedEdgePartitions.lean), [native audit](../../lean/p070-connected-six/threshold936/ThresholdAudit.lean). Earlier manuscript versions remain immutable.

The [subsequent threshold 802 native proof](../../lean/p070-connected-six/threshold802/README.md) retains the same finite simple cubic, 3-vertex- and 3-edge-connected counterexample construction with 267s edges for all s>=802; residue guards 804/670/536. See [actual theorem](../../lean/p070-connected-six/threshold802/Conjectures/ConnectedEdgePartitions.lean), [native audit](../../lean/p070-connected-six/threshold802/ThresholdAudit.lean). Earlier manuscripts remain immutable.

A [separate four-copy modular refinement](../../lean/p070-connected-six/threshold648-mod3/README.md) gives actual simple cubic 3-connected counterexamples with 215s edges for s>=648 divisible by 3. Earlier uniform802 remains true; no uniform648 claim, no minimum. [Native terminal](../../lean/p070-connected-six/threshold648-mod3/Conjectures/ConnectedEdgePartitions.lean), [independent audit](../../lean/p070-connected-six/threshold648-mod3/ThresholdAudit.lean).

[Separate uniform threshold 658 native proof](../../lean/p070-connected-six/threshold658/README.md) supplies finite simple cubic 3-vertex- and 3-edge-connected counterexamples with 219s edges for every s>=658. The earlier modular 648/215s proof remains a strong restricted case. [Native terminal](../../lean/p070-connected-six/threshold658/Conjectures/ConnectedEdgePartitions.lean), [actual audit](../../lean/p070-connected-six/threshold658/ThresholdAudit.lean). No least threshold asserted.

[Separate uniform threshold 579 native proof](../../lean/p070-connected-six/threshold579/README.md). For every natural s>=579, the native original theorem gives a finite simple cubic 3-vertex and 3-edge connected graph with exactly 165s edges and no connected s-partition. Residue-specific sufficient bounds 498/415/581 for residues 0/1/2. At s=579 there are 95,535 edges. Neither the least threshold nor first refutation is claimed. The new 166-vertex/249-edge skeleton uses a 5-by-5 cubic circulant with three Ellingham–Horton minus-root copies. All incidence/fan paths and the low-eight and leaf-pruning boundary are certified in the original graph proof. Pruning changes the selected relation only, not the original partition. [Actual terminal](../../lean/p070-connected-six/threshold579/Conjectures/ConnectedEdgePartitions.lean) and [audit](../../lean/p070-connected-six/threshold579/ThresholdAudit.lean). No new typeset paper version at this source release.

[Separate uniform threshold 537 native proof](../../lean/p070-connected-six/threshold537/README.md). For every natural s>=537, an exact native theorem gives a finite simple cubic 3-vertex- and 3-edge-connected graph with 153s edges and no connected s-partition. Residue-specific sufficient guards for residues 0/1/2 are 462/385/539. At s=537 there are 82,161 edges. This is not a least threshold claim. The 154-vertex skeleton uses three Georges-Kelmans minus-root copies; the prior non-Hamiltonian graph is not a new discovery. [Actual terminal](../../lean/p070-connected-six/threshold537/Conjectures/ConnectedEdgePartitions.lean) and [audit](../../lean/p070-connected-six/threshold537/ThresholdAudit.lean). No new typeset paper version at this source release.

- [Smaller cubic counterexamples to connected edge partitions: from 53868 to 537, v0.3 (PDF)](threshold2008/v0.3/paper.pdf); [version and sources](threshold2008/v0.3/VERSION.md). Native cloud AMS 19-page PDF.
