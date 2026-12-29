# Four-copy uniform threshold 658

Exact pinned Lean4.35.0 / Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679. This is a separate version alongside the [earlier residue-zero 648 proof](../threshold648-mod3/README.md) and the [uniform 802 proof](../threshold802/README.md); the earlier proofs retain their stated scopes.

The native terminal `ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge658` proves a finite simple cubic graph both 3-vertex-connected and 3-edge-connected with no connected s-partition and exactly 219s edges for every s>=658. Sufficient residue guards 660, 550, 440 respectively modulo three. Actual 658 example has 144102 edges. New 220-vertex/330-edge skeleton uses a 6-by-6 cubic bipartite circulant, replacing C0..C3 by four Horton minus-root copies; unlike the 216-vertex geometry it has no divisibility obstruction. The separate 648 result for 3|s uses 215s edges and remains a stronger subcase. No optimality or first refutation claimed.

Original Davis/Claude construction, formalized by Hossain/Claude at upstream commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16; exact original [MIT license](LICENSE), [historical original attribution](../threshold802/prior2008-UPSTREAM_PROVENANCE.md), [upstream source hashes](../threshold802/UPSTREAM_SHA256SUMS.txt) and earlier patch chain retained. [Exact incremental 648-mod3-to-658 patch](PATCH-648-MOD3-TO-658.diff). Twelve versioned Lean files including seven previous byte-identical sources and five revisions, two actual inherited independent objects reused and ten native checks. [Scope and verification](VERIFICATION.md), [actual receipt](THRESHOLD658-RECEIPT.json), [native independent audit](ThresholdAudit.lean), [60 actual axiom reports](AXIOMS.txt) all standard-three/subsets/none. 62.2654s accepted, zero diagnostic rejects in this increment.

Historical source comments not assertions on new geometry.

To rebuild this release, run `lake exe cache get` and then `bash replay.sh` in this directory.

See the [manual driver and historical checksums](../README.md#manual-replay-of-the-historical-thresholds).
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52534688152/job/162536919442) checked 11 catalogue declarations.
This job also covers the [combined 646 result](MIXED.md). Use `bash replay-646.sh` for that extended build.
