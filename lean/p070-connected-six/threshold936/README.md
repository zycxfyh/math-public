# Sufficient threshold 936 for nonexistence of connected edge partitions

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Separate versioned source tree retains the immutable [threshold 2008](../threshold2008/README.md) and [threshold 1204](../threshold1204/README.md) proofs, original [MIT license](LICENSE), [complete original attribution](prior2008-UPSTREAM_PROVENANCE.md), [upstream source hashes](UPSTREAM_SHA256SUMS.txt), exact [upstream-to-2008 patch](prior2008-PATCH.diff), [2008-to-1204 patch](prior1204-PATCH-FROM-2008.diff), and [1204-to-936 patch](PATCH-FROM-1204.diff). Original construction Davis/Claude, Hossain/Claude Lean formalization at upstream commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16, retained as attributed.

Seven versioned Lean sources include four byte-identical prior sources, three modified; three inherited source/object modules reused and four actual dependent checks, incl. Graph rechecked to the same object. Exact original theorem `ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge936`: every integer s>=936 admits a finite simple cubic 3-vertex-connected, 3-edge-connected graph with exactly 267s edges and no original connected s-partition, even with smaller final part. Sufficient residue bounds 804, 670, 938 respectively modulo 3; no first refutation or minimum claim. Guard failures concern only this sufficient condition.

[Scope and actual verification](VERIFICATION.md), [axiom reports](AXIOMS.txt), [sanitized receipt](VERIFICATION.json), [terminal source](Conjectures/ConnectedEdgePartitions.lean), [native audit](ThresholdAudit.lean). 48 standard-three/subset/axiom-free reports, 29.6027s accepted, 75.7451s all including three rejected diagnostics retained privately, peak 2,049,588 KiB.

To rebuild this release, run `lake exe cache get` and then `bash replay.sh` in this directory.

See the [manual driver and historical checksums](../README.md#manual-replay-of-the-historical-thresholds).
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677200) checked 3 catalogue declarations.
