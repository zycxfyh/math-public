# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/81b7db2e2c8aa320bd1954f3d487b3fccbf98d7e/lean/p029-imm-split3)
contains all 35 native Lean source modules accepted in the recorded
qualification (9 initial modules, 13 marked bridges and 13 final
classification modules). Lean 4.35.0
(eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.

- [Original R-only hypotheses and exact catalogue](../../../lean/p029-imm-split3/SplitThreeOriginalFinal.lean):
  `P029.OriginalFinal.original_finitely_generated_catalog` and
  `P029.OriginalFinal.fixed_binary_split_classification`.
- [The finite catalogue](../../../lean/p029-imm-split3/SplitThreeFinalCatalog.lean).
- [Dimension cases](../../../lean/p029-imm-split3/SplitThreeDimensionMiddle.lean).
- [(2,2) marked action classification](../../../lean/p029-imm-split3/SplitThreeTwoTwoClassification.lean).
- [(3,2) marked action classification](../../../lean/p029-imm-split3/SplitThreeThreeTwoClassification.lean).
- [Independent final import](../../../lean/p029-imm-split3/AuditOriginalP029.lean).

- [Exact source manifest](../../../lean/p029-imm-split3/SHA256SUMS),
  SHA-256 `fb953820989f9ae05424df2e64dcc8483d8f01bc610060c301231f75513171ef`.
- [Recorded native qualification and archive digests](../../../lean/p029-imm-split3/VERIFICATION.md).
- [Replay instructions](../../../lean/p029-imm-split3/README.md) and
  [driver](../../../lean/p029-imm-split3/replay.sh).

The final independent import exited 0 in 2.433 s, with seven
standard-axiom reports and five rejecting/distinctness controls.
The exact fixed-ring classification is 107 ordinary R-linear classes,
with dimension split 1+70+35+1. It does not cover nonsplit rings,
larger radicals, general-field class counts, or transport by ring
automorphisms. The original dimension pairs and their existence
are attributed to Leoreanu-Fotea and Cumpăratu, arXiv:2612.40528v1,
Corollary 6.21; the manuscript addresses a restricted case of Problem 9.1.

The recorded native qualification is the earlier proof run, not a
fresh execution of the publicly released checkout or an external
checker run.
