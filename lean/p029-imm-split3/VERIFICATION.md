# Native verification

- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- 35 modules actually compiled: 9 initial, 13 marked bridges and
  13 final classification modules. Each stage included an independent
  import; all final selected declarations use only the standard three axioms.
- Final independent import exit 0, 2.433 s, seven axiom reports with
  five rejecting/distinctness controls.
- Source archive SHA-256: `095585aab174b51931769b464c67c9a84a41020cc34ad83d674d681874190fc8`.
- Full verification archive SHA-256: `aaae6f1e68315c5ed05c23913fa8332fe1270354700ec49fe1024a34f6a8fbc7`.
- Exact qualification receipt SHA-256: `c8055b12857c7e52c52967cf6912d416efef1af75a5b34fd06ae4178a77a6723`.
- Public source manifest SHA-256: `fb953820989f9ae05424df2e64dcc8483d8f01bc610060c301231f75513171ef`.
- Native final audit SHA-256: `da1336ac82aaa42afc34ef64f2dc9a422f1e06ae4142b3f27a5b78f265d3351d`.

```text
'P029.OriginalFinal.fixed_binary_split_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.OriginalFinal.original_finitely_generated_catalog' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.AuditOriginal.wrong_total_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.AuditOriginal.regular_dual_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.AuditOriginal.middle_two_three_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.AuditOriginal.regular_middle_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'P029.AuditOriginal.dual_middle_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and external checker runs have not
been performed.
