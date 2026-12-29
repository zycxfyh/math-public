# Sufficient threshold 1204 for nonexistence of connected edge partitions

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. This separate versioned source tree retains the immutable earlier [threshold 2008 proof](../threshold2008/README.md), original [MIT license](LICENSE) and [complete prior provenance](prior2008-UPSTREAM_PROVENANCE.md), [upstream source hashes](UPSTREAM_SHA256SUMS.txt), [original upstream-to-2008 exact patch](prior2008-PATCH.diff), and [exact incremental 2008-to-1204 patch](PATCH-FROM-2008.diff). The patches and unchanged license, upstream-source digests, four old source files and four object hashes were checked against the archived earlier package and its public Git blobs. Exact original-source attribution to the cited Davis/Claude construction and Hossain/Claude Lean proof at upstream commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16 remains intact.

The seven versioned Lean source files include four byte-identical prior sources. Three inherited source/object modules were reused; four dependent native modules were actually rechecked (three modified source files plus Graph, whose object remains byte-identical). The incremental proof adds a stronger inside-degree argument and deficit arithmetic; no new first refutation or optimum threshold.

Native `ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge1204`: every integer s >= 1204 admits a finite simple cubic 3-vertex-connected, 3-edge-connected graph with exactly 267s edges and no original connected s-partition even allowing a smaller final part. The sufficient residue-specific thresholds are 1206, 1072 and 938 respectively modulo three. No claim of minimum. The three negative controls reject only the sufficient guard; they do not disprove other smaller counterexamples.

Keep the pinned Lake manifest and obtain the official Mathlib cache. The driver verifies the checksums before compiling.

```sh
lake exe cache get
bash replay.sh
```

See [native verification and scope](VERIFICATION.md), [independent axiom list](AXIOMS.txt), [sanitized receipt](VERIFICATION.json), [actual theorem source](Conjectures/ConnectedEdgePartitions.lean), and [native audit](ThresholdAudit.lean). 45 actual standard-three/subset/axiom-free reports, 26.8445 s accepted and 53.6206 s total (two genuine rejected diagnostic attempts retained privately), peak 2,056,132 KiB. The original receipt excludes private logs and compiled objects.

See the [manual driver and historical checksums](../README.md#manual-replay-of-the-historical-thresholds).
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677313) checked 4 catalogue declarations.
