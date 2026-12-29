# Connected six-edge partitions of inflated bipartite cubic skeletons

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The nine native Lean sources and build order retain their exact qualified bytes and original names. The driver checks the manifest and dependency pin before sequential compilation. The historical qualification used this exact toolchain; a fresh public-checkout replay has not yet been performed. See [verification](VERIFICATION.md) and [sanitized receipt](VERIFICATION.json).

## Separate threshold strengthening (MIT derivative)

[Threshold 2008 and stronger residue-specific sufficient bounds](threshold2008/README.md): seven exact modules (four unchanged MIT upstream, two modified, one new audit), prior nine Section 6 sufficiency sources unchanged. The combined P070 group now contains sixteen tracked native sources. This development has its own pinned replay and exact license, patch and attribution.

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

## Uniform threshold 579

[Threshold 579](threshold579/README.md). For every natural s>=579, the native original theorem gives a finite simple cubic 3-vertex and 3-edge connected graph with exactly 165s edges and no connected s-partition. Residue-specific sufficient bounds 498/415/581 for residues 0/1/2. At s=579 there are 95,535 edges. Neither the least threshold nor first refutation is claimed. The new 166-vertex/249-edge skeleton uses a 5-by-5 cubic circulant with three Ellingham–Horton minus-root copies. All incidence/fan paths and the low-eight and leaf-pruning boundary are certified in the original graph proof. Pruning changes the selected relation only, not the original partition. Eleven physical source files, nine actual checks and two inherited independent objects; prior658/648 modulo three and earlier cases preserved.

## Uniform threshold 537

[Threshold 537](threshold537/README.md). For every natural s>=537, an exact native theorem gives a finite simple cubic 3-vertex- and 3-edge-connected graph with 153s edges and no connected s-partition. Residue-specific sufficient guards for residues 0/1/2 are 462/385/539. At s=537 there are 82,161 edges. This is not a least threshold claim. The 154-vertex skeleton uses three Georges-Kelmans minus-root copies; the prior non-Hamiltonian graph is not a new discovery. 15 physical sources, 9 exact native checks, 6 independently verified pairs reused, 62 fresh axiom reports. Earlier versions retained.
