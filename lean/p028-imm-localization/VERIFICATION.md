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
