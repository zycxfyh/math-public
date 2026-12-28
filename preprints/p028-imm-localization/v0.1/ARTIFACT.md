# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/dc43c13368a03eb52229581468c968a478a38bfd/lean/p028-imm-localization) contains the 11 native
Lean proof modules (six original, five arbitrary-rank increment).
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc),
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

- [Original negative theorem](../../../lean/p028-imm-localization/IMM28Final.lean): `IMM28.original_problem_9_2_negative`.
- [Arbitrary-rank original counterexample and exact generator rank](../../../lean/p028-imm-localization/IMM28GeneralLocalization.lean):
  `IMM28.GeneralRank.original_problem_9_2_arbitrary_rank`,
  `IMM28.GeneralRank.exact_free_generator_rank`.
- [Actual native endomorphism-module localization comparison](../../../lean/p028-imm-localization/IMM28EndLocalization.lean):
  `IMM28.GeneralRank.native_end_localization_deficit`, codimension d²−1.
- [Sharpness for the specified hyperplane rigidity mechanism](../../../lean/p028-imm-localization/IMM28HyperplaneRigidity.lean):
  `IMM28.GeneralRank.at_most_d_not_rigid`.
- [Independent final import](../../../lean/p028-imm-localization/AuditIMM28General.lean).
- [Exact source manifest](../../../lean/p028-imm-localization/SHA256SUMS),
  SHA-256 `21d8831a20a97f2b5bea39500ec4d18cacfb2ddd345447709a6a44ea47001cd1`.
- [Recorded native qualification and archive digests](../../../lean/p028-imm-localization/VERIFICATION.md).
- [Exact native build order](../../../lean/p028-imm-localization/BUILD_ORDER.txt) and
  [driver](../../../lean/p028-imm-localization/replay.sh). In a checkout of the pinned proof, run lake update, lake exe cache get, then bash replay.sh from lean/p028-imm-localization.

The original six modules and independent 21 reports were preserved.
The incremental audit exited 0 in 3.411 s with nine standard-axiom
reports and five rejecting controls. The mathematical statement is an
original Problem 9.2 counterexample for every field and finite rank
d≥2, finitely generated and faithful but not finitely presented, whose
native localization is not IMM. The d+1 hyperplane sharpness is for
the scalar-rigidity construction, not a universal lower bound on all
IMM constructions.

The original paper, Stacks Project Lemma 10.10.2 and Hitchin's projective
frame theorem are cited prior work. The recorded qualification is the
earlier native proof run, not a fresh public checkout or external checker run.
