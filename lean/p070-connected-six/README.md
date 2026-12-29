# Connected six-edge partitions of inflated bipartite cubic skeletons

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The nine native Lean sources and build order retain their exact qualified bytes and original names. The driver checks the manifest and dependency pin before sequential compilation. The [public kernel replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677226) checked the nine catalogue declarations for this sufficiency result. See [verification](VERIFICATION.md) and [sanitized receipt](VERIFICATION.json).

## Counterexamples from 646

The [combined construction](threshold658/MIXED.md) gives a counterexample for
every integer $s\ge646$. Use $215s$ edges when $3$ divides $s$ and $219s$
otherwise. The [uniform 658 result](threshold658/README.md) still gives
$219s$ for all residues starting at 658. For the combined theorem use
`bash replay-646.sh` in `threshold658` or select
`p070-connected-six/threshold658` in the [workflow](../../.github/workflows/lean.yml).

## Manual replay of the historical thresholds

The 1204, 936, 802, 648-mod-3 and 658 releases each ship a standalone
`replay.sh`. In the selected directory, obtain the pinned dependencies
with `lake exe cache get`, then run `bash replay.sh`. Each driver checks
the source manifest, Lean commit and Mathlib revision. It uses a fresh
temporary directory for objects, stops on the first failed compilation
and rejects a missing object or an incomplete proof warning. No existing
project objects are needed or overwritten. For kernel replay of the
catalogue declarations, use the corresponding GitHub job.

The original receipts record the manifests at publication. Their
[original scripts and manifests](https://github.com/zycxfyh/math-public/tree/9f470dc2b3a95d6a3367e70ab9db2c97a5f6d0f0/lean/p070-connected-six)
remain available at the archived revision. Only the checksum for
`replay.sh` changed in each active source manifest. The proofs,
build orders, patches and historical receipts are unchanged.

## Separate threshold strengthening (MIT derivative)

[Threshold 2008 and stronger residue-specific sufficient bounds](threshold2008/README.md): seven exact modules (four unchanged MIT upstream, two modified, one new audit), prior nine Section 6 sufficiency sources unchanged. This first extension brought the two releases to sixteen sources. This development has its own pinned replay and exact license, patch and attribution.

## Subsequent threshold 1204

[Threshold 1204](threshold1204/README.md) sharpens the same MIT derivative without changing the earlier threshold2008 source tree or unrelated Section6 proof. Seven versioned sources (four byte-identical prior sources, three modified; four actual dependent rechecks). The threshold proof remains a separate sufficient bound, 1206/1072/938 by residue, not an optimum or first refutation.

## Subsequent threshold 936

[Threshold 936](threshold936/README.md) further sharpens the same MIT derivative; seven physical version files, four byte-identical prior sources, three revisions, four actual checks. Earlier threshold2008 and threshold1204 trees unchanged. Uniform sufficient threshold 936, residue thresholds 804/670/938, not optimal.

## Subsequent threshold 802

[Threshold 802](threshold802/README.md) sharpens the same MIT derivative by exclusion-aware counting. Eleven versioned Lean files including four byte-identical prior sources, three revised and four additional, eight actual checks. Earlier threshold2008/1204/936 trees unchanged. Uniform sufficient 802 and residue 804/670/536, not optimum.

## Smaller residue-zero threshold 648

[648 mod3](threshold648-mod3/README.md) is an independent refinement on a 216-vertex four-copy skeleton, giving 215s edges under s>=648 and 3|s. The uniform 802 result remains unchanged. Twelve physical version sources, six identical to prior802, five revised and one additional; ten actual checks, two reused. No all-residue 648 or optimum claim.

## Uniform threshold 658

[Threshold 658](threshold658/README.md) gives the original connected-edge partition counterexamples for every s>=658, 219s edges, using the distinct 220-vertex four-copy skeleton. Separate 648 mod3/215s and earlier uniform results remain unchanged. Twelve physical version files, seven identical prior sources and five revised; ten actual checks, two inherited objects. Residue guards 660/550/440, no optimality claim.
