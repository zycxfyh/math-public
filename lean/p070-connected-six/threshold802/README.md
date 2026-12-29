# Sufficient threshold 802 for nonexistence of connected edge partitions

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Separate versioned source tree retains immutable [threshold 2008](../threshold2008/README.md), [threshold 1204](../threshold1204/README.md), [threshold 936](../threshold936/README.md), original [MIT license](LICENSE), [complete attribution](prior2008-UPSTREAM_PROVENANCE.md), [upstream source hashes](UPSTREAM_SHA256SUMS.txt), and exact patches [upstream-to-2008](prior2008-PATCH.diff), [2008-to-1204](prior1204-PATCH-FROM-2008.diff), [1204-to-936](prior936-PATCH-FROM-1204.diff), [936-to-802](PATCH-FROM-936.diff). Original construction Davis/Claude, Hossain/Claude Lean formalization at upstream commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16 retained as attributed.

Eleven versioned Lean files: four byte-identical prior sources, three modified and four additional sources. Three inherited source/object modules reused and eight actual dependent checks, including Graph rechecked to the identical object. The native `ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge802`: every integer s>=802 admits a finite simple cubic 3-vertex-connected, 3-edge-connected graph with exactly 267s edges and no original connected s-partition even allowing a smaller last part. Sufficient residue guards 804, 670, 536 modulo three, respectively. No first refutation or optimality claim. Guard failures concern only this sufficient condition.

[Scope and verification](VERIFICATION.md), [axiom reports](AXIOMS.txt), [sanitized receipt](VERIFICATION.json), [terminal](Conjectures/ConnectedEdgePartitions.lean), [native audit](ThresholdAudit.lean). 56 standard-three/subset/axiom-free reports, 39.9994s accepted, 66.2461s all including six rejected diagnostics retained privately, peak 2,058,928 KiB.

To rebuild this release, run `lake exe cache get` and then `bash replay.sh` in this directory.

See the [manual driver and historical checksums](../README.md#manual-replay-of-the-historical-thresholds).
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464676953) checked 3 catalogue declarations.
