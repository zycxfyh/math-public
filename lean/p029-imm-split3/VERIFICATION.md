# Verification

## Arbitrary-field extension

The 12 files in [FIELD-SHA256SUMS](FIELD-SHA256SUMS) were compiled
against the original 35-module base with the pins below. A separate Lean
import checked 43 declaration names, defining modules and exact axiom sets.
The proof export for these 43 declarations and their dependencies was
145,692,095 bytes. LeanChecker accepted the export using Lean's own kernel.
All 43 reports list `propext`, `Classical.choice` and `Quot.sound`.

[FieldAudit](FieldAudit.lean) restates the endomorphism image condition.
It proves that any exhaustive family of valid, pairwise inequivalent
representatives has the claimed size. Separate checks specialize the
count to field orders 2, 3 and 4 and reject 1,479 at order 4.

The [public catalogue](../formalization.yaml) retains the two original
targets and adds all 43 checked declarations. The GitHub PR workflow
replays their combined closure. Export size can change with the target list.

## Original binary catalogue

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

The [public binary replay](https://github.com/zycxfyh/math-public/actions/runs/52496388634/job/162407139378)
checked both original catalogue targets from source. The archive digests
above refer to the original binary release.
