# Native verification (28 December 2026)

- Lean 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Six modules accepted, original statement plus independent import;
  21 independent axiom checks report only the usual three axioms or none.
- Actual negative controls include the non-IMM localization and the
  projection not scalar; three-line preservation also has native controls.
- Full historical verification archive SHA-256: `d4952b1814bd38e18c6178769ef49bdaa88534748d0b499fb1c4732c40011750`.
- Exact historical kernel receipt SHA-256: `a3f013ba2cb8a7353f41b375f01ceb7d61435662a1db4b274fd4fd7323ad843e`.
- Independent native audit log SHA-256: `6718a3056c8878dfa541a5dd096075e3da8712058ead25b96b3ab724e28dcce1`.
- Terminal statement source SHA-256: `40731f5dbb035ff2da99418a46e475a01ac02ed1cb700c671b46888d2bdf2550`.
- Public exact six-source manifest: `985fa1c64c8651fe97379b890f6d66272d5a067bd464bcc224ceebfc708de688`.

Native import axiom output:

```text
'IMM28.localized_ring' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.end_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.coordinate_equations' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.tail_diagonal_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.all_endomorphisms_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.M_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.M_isIMM' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.tailQuot_isLocalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.localized_notIMM' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.binary_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.K_not_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.M_not_finitely_presented' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.M_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.binary_idempotence' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.original_problem_9_2_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.boolean_ring_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28IndependentAudit.actual_source_imm' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28IndependentAudit.actual_localized_nonimm' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28IndependentAudit.projection_not_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28IndependentAudit.distinct_third_line_control' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Fresh public replay and a separate external proof checker have not been
run for this exact source closure.

## Arbitrary finite generator rank increment

The original six modules remain byte-identical. Five further modules
were accepted under the same Lean 4.35.0 / Mathlib 56a0058 pin,
including an independent native import (exit 0, 3.411 s; nine
standard-only axiom reports, five controls). The full eleven-module
order is now in BUILD_ORDER.txt. The final proof reaches the original
arbitrary field and every finite rank d >= 2 construction, actual
native localization of its endomorphism module, exact minimal free
generator rank and scalar endomorphism comparison of codimension d²−1.

- Exact source archive SHA-256: `9d0e8cad88b40d467931d2aac628ec55d8feb1d45abcad06eb7eef190b5479cd`.
- Full qualification archive SHA-256: `3e9579e7f1cc28098fffcd7a7b2552ae81f91699740e8bcc613728e668c3ad8d`.
- Qualification receipt SHA-256: `4d6fd7cb4c5f85cb646b83d694d18eb54752ed324a19c07c226c35659d3406e4`.
- Current eleven-source manifest SHA-256: `21d8831a20a97f2b5bea39500ec4d18cacfb2ddd345447709a6a44ea47001cd1`.
- Independent increment audit SHA-256: `7a26bc669c869d7c1f3a318a537ede5d47ab15f295a631e7b70882869e774eaf`.

```text
'IMM28.GeneralRank.original_problem_9_2_arbitrary_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.native_end_localization_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.exact_free_generator_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.at_most_d_not_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.IndependentAudit.omit_sum_not_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.IndependentAudit.rank_one_all_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.IndependentAudit.no_deficit_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.IndependentAudit.binary_rank3_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'IMM28.GeneralRank.IndependentAudit.binary_rank4_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
```
