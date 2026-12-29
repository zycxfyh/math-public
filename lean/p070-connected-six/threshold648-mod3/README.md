# Four-copy refinement for residue-zero sizes, threshold 648

Exact pinned Lean4.35.0 / Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679. This is a separate version, not a replacement of the [uniform 802 proof](../threshold802/README.md) or earlier native 936/1204/2008 versions.

The native terminal `ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge648_mod3` gives a finite simple cubic graph both 3-vertex-connected and 3-edge-connected with no connected s-partition and exactly 215s edges when s>=648 AND s%3=0. At 648 the graph has 139,320 edges. This is not a universal bound for all s>=648, nor a minimum or first refutation. The earlier proposed uniform 646 construction with 215s edges cannot hold for the nonzero residues because a cubic graph has a number of edges divisible by three; it does not rule out alternative graph constructions. Only the verified final source is included, not the rejected draft.

Original Davis/Claude construction, formalized by Hossain/Claude at upstream commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16; exact original [MIT license](LICENSE), [historical complete attribution](../threshold802/prior2008-UPSTREAM_PROVENANCE.md), [upstream source hashes](../threshold802/UPSTREAM_SHA256SUMS.txt) and preceding patches retained via the immutable prior versions. [Exact 802-to-648 modular patch](PATCH-802-TO-648-MOD3.diff). Twelve versioned Lean files, six byte-identical prior sources, five revised, one additional. Two inherited proof objects reused and ten actual accepted checks. See [scope](VERIFICATION.md), [actual receipt](THRESHOLD648-MOD3-RECEIPT.json), [actual native audit](ThresholdAudit.lean) and [53 raw axiom reports](AXIOMS.txt), only standard three/subsets/none.

Historical module/source comments are not claims about the new size.

To rebuild this release, run `lake exe cache get` and then `bash replay.sh` in this directory.

See the [manual driver and historical checksums](../README.md#manual-replay-of-the-historical-thresholds).
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677014) checked 3 catalogue declarations.
The [combined 646 result](../threshold658/MIXED.md) varies the edge count by residue.
