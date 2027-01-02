# Connected six-edge partitions of inflated cubic skeletons

## Current editorial edition (threshold2008) v0.4

[PDF](threshold2008/v0.4/paper.pdf) · [Editable LaTeX](threshold2008/v0.4/paper.tex) · [Bibliography](threshold2008/v0.4/references.bib) · [Version record](threshold2008/v0.4/VERSION.md) · [Proof and render evidence](threshold2008/v0.4/ARTIFACT.md) · [Render quality](threshold2008/v0.4/RENDER-QUALITY.json). Editorial revision of the [preceding edition](threshold2008/v0.3/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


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

**Current exact Lean theorem (PR #50).** For every finite simple cubic skeleton $S$ and every choice of ordered endpoints on its edges, the specified two-terminal inflation $G(S)$ admits a connected six-edge partition if and only if $S$ is bipartite. The statement refers to the same color-independent graph in both directions, uses its actual native edge set, and assumes neither connectedness nor bridgelessness of $S$. The partition is a bijection from a group index times `Fin 6` onto the edge set, with each part connected in the induced line graph.

The sufficient direction reuses finite Hall matching and the explicit local grouping from v0.1, transported along a graph isomorphism to the order-independent construction. Necessity is independently formalized by extracting attachment fragments from an arbitrary actual partition, obtaining the allowed local label pairs and vertex profiles, and applying a finite integer-charge argument on the skeleton incidences. Barát, Blázsik, Máčajová and Mazák, [arXiv:2612.40746v1, Section 6, Lemma 6.2](https://arxiv.org/html/2612.40746v1#S6), already proved the necessary direction for their 2-edge-connected skeletons.

- [Exact terminal `ConnectedSix.raw_cubic_partition_iff`](https://github.com/zycxfyh/math-public/blob/1c251f21380cc88df6a40a70a18fa8d83f2baa98/lean/p070-inflation-iff-438/ConnectedSixRawExtraction.lean#L334-L337).
- [Complete immutable source and verification record](https://github.com/zycxfyh/math-public/tree/1c251f21380cc88df6a40a70a18fa8d83f2baa98/lean/p070-inflation-iff-438), including the native audit of 26 named declarations (only standard Lean axioms), three genuine false controls and the exact source manifest. The independent [Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53254238849/job/164918454274) compiled all 15 modules and checked the names, defining modules and axiom sets of all 26 declarations; [PR #50](https://github.com/zycxfyh/math-public/pull/50) was merged after successful Lean and [Atlas](https://github.com/zycxfyh/math-public/actions/runs/53254238835) checks.

This is a characterization of the specified inflation, not of every cubic graph and not a solution to the general 3-edge-connected conjecture. The two-edge-cut replacement family and the separate larger-part-size threshold constructions below are distinct mathematical scopes.

**Historical manuscript.** The [v0.1 PDF](v0.1/paper.pdf) and [version and sources](v0.1/VERSION.md) are preserved unchanged: that version proves sufficiency, also in a more general bipartite cubic incidence presentation without simple-graph or connectedness assumptions, and obtains the mathematical iff on the original bridgeless domain by citing the prior necessity. It predates the new native extraction and both-direction verification. Its [original native terminal](../../lean/p070-connected-six/ConnectedSixFinal.lean), [graph reduction](../../lean/p070-connected-six/ConnectedSixOriginal.lean), [connected-partition predicate](../../lean/p070-connected-six/ConnectedSixPartition.lean), [qualification](../../lean/p070-connected-six/VERIFICATION.md) and [replay instructions](../../lean/p070-connected-six/README.md) remain available. The [external 53,868 counterexample result](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/) cited in v0.1 is not independently replayed by this inflation proof.

## Strengthening the sufficient size threshold for the original general counterexamples

The separate [MIT derivative of the original Davis/Claude construction and Hossain/Claude Lean proof](../../lean/p070-connected-six/threshold2008/README.md) proves the uniform sufficient threshold s>=2008, improving the earlier 53868; stronger sufficient residue thresholds are 2010 (0 mod3), 1474 (1 mod3), 1742 (2 mod3). The native graph is simple cubic, 3-vertex-connected and 3-edge-connected, exactly 267s edges, and has no connected s-partition in the original definition even allowing a smaller final part. The bound is sufficient; optimality is not established. This is separate from the earlier Section 6 converse on a two-edge-cut family.

[Actual native strengthened theorem](../../lean/p070-connected-six/threshold2008/Conjectures/ConnectedEdgePartitions.lean), [independent audit](../../lean/p070-connected-six/threshold2008/ThresholdAudit.lean), [exact mathematical modification and credit](../../lean/p070-connected-six/threshold2008/UPSTREAM_PROVENANCE.md).

- [Reducing the threshold for connected edge-partition counterexamples from 53868 to 2008, v0.1 (PDF)](threshold2008/v0.1/paper.pdf); [version and sources](threshold2008/v0.1/VERSION.md).

A [subsequent native strengthening](../../lean/p070-connected-six/threshold1204/README.md) reduces the uniform sufficient threshold to s>=1204, with residue-specific sufficient thresholds 1206, 1072, 938. The [actual theorem](../../lean/p070-connected-six/threshold1204/Conjectures/ConnectedEdgePartitions.lean) and [independent audit](../../lean/p070-connected-six/threshold1204/ThresholdAudit.lean) retain the original graph, exact 267s edges and no connected s-partition even allowing the smaller final part. Exact prior 2008 version still immutable; no optimality claim.

- [Reducing the threshold for connected edge-partition counterexamples from 53868 to 1204, v0.2 (PDF)](threshold2008/v0.2/paper.pdf); [version and sources](threshold2008/v0.2/VERSION.md).

The [subsequent threshold 936 native proof](../../lean/p070-connected-six/threshold936/README.md) gives the same original simple cubic, 3-vertex- and 3-edge-connected counterexamples with 267s edges for all s>=936; residue thresholds 804/670/938. See [actual theorem](../../lean/p070-connected-six/threshold936/Conjectures/ConnectedEdgePartitions.lean), [native audit](../../lean/p070-connected-six/threshold936/ThresholdAudit.lean). Earlier manuscript versions remain immutable.

The [subsequent threshold 802 native proof](../../lean/p070-connected-six/threshold802/README.md) retains the same finite simple cubic, 3-vertex- and 3-edge-connected counterexample construction with 267s edges for all s>=802; residue guards 804/670/536. See [actual theorem](../../lean/p070-connected-six/threshold802/Conjectures/ConnectedEdgePartitions.lean), [native audit](../../lean/p070-connected-six/threshold802/ThresholdAudit.lean). Earlier manuscripts remain immutable.

A [separate four-copy modular refinement](../../lean/p070-connected-six/threshold648-mod3/README.md) gives actual simple cubic 3-connected counterexamples with 215s edges for s>=648 divisible by 3. Earlier uniform802 remains true; no uniform648 claim, no minimum. [Native terminal](../../lean/p070-connected-six/threshold648-mod3/Conjectures/ConnectedEdgePartitions.lean), [independent audit](../../lean/p070-connected-six/threshold648-mod3/ThresholdAudit.lean).

[Separate uniform threshold 658 native proof](../../lean/p070-connected-six/threshold658/README.md) supplies finite simple cubic 3-vertex- and 3-edge-connected counterexamples with 219s edges for every s>=658. The earlier modular 648/215s proof remains a strong restricted case. [Native terminal](../../lean/p070-connected-six/threshold658/Conjectures/ConnectedEdgePartitions.lean), [actual audit](../../lean/p070-connected-six/threshold658/ThresholdAudit.lean). No least threshold asserted.

[Separate uniform threshold 579 native proof](../../lean/p070-connected-six/threshold579/README.md). For every natural s>=579, the native original theorem gives a finite simple cubic 3-vertex and 3-edge connected graph with exactly 165s edges and no connected s-partition. Residue-specific sufficient bounds 498/415/581 for residues 0/1/2. At s=579 there are 95,535 edges. The bound is sufficient, not established as the least threshold. The new 166-vertex/249-edge skeleton uses a 5-by-5 cubic circulant with three Ellingham–Horton minus-root copies. All incidence/fan paths and the low-eight and leaf-pruning boundary are certified in the original graph proof. Pruning changes the selected relation only, not the original partition. [Actual terminal](../../lean/p070-connected-six/threshold579/Conjectures/ConnectedEdgePartitions.lean) and [audit](../../lean/p070-connected-six/threshold579/ThresholdAudit.lean). No new typeset paper version at this source release.

[Separate uniform threshold 537 native proof](../../lean/p070-connected-six/threshold537/README.md). For every natural s>=537, an exact native theorem gives a finite simple cubic 3-vertex- and 3-edge-connected graph with 153s edges and no connected s-partition. Residue-specific sufficient guards for residues 0/1/2 are 462/385/539. At s=537 there are 82,161 edges. This is not a least threshold claim. The 154-vertex skeleton uses three Georges-Kelmans minus-root copies; the prior non-Hamiltonian graph is not a new discovery. [Actual terminal](../../lean/p070-connected-six/threshold537/Conjectures/ConnectedEdgePartitions.lean) and [audit](../../lean/p070-connected-six/threshold537/ThresholdAudit.lean). No new typeset paper version at this source release.

- [Smaller cubic counterexamples to connected edge partitions: from 53868 to 537, v0.3 (PDF)](threshold2008/v0.3/paper.pdf); [version and sources](threshold2008/v0.3/VERSION.md). Native cloud AMS 19-page PDF.
