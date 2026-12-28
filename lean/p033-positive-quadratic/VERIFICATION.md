# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- Base: 11 modules including independent AuditP033, 29 audited declarations.
- Extension: 4 further modules including independent AuditRank, 11 audited declarations (5.1609119 s).
- Source manifest SHA-256: `f9147d412350269268823398f5c0f23b9be4cf43bf57619a2b19abcc70378e60`.
- Base source archive: `dfcc7958cfa817e637f109060e3e61dad9639b2dbfaed666c92383cf45db5df6`; full archive: `bb586b2cd1daa38dac14aae2ae6c5f2b178fa24a2236eab628d12b129c092824`.
- Extension source archive: `cd41aed337a61260df57463f1a16b72eb679a5ac846a98317798b1afacf52ca6`; full archive: `df573b51f5bbdfe6b939778d89c73a4343eefe6d74ad717e5d2ec2834bccd4ae`.
- Terminal source OriginalTrainAnswer.lean: `640f75a33766134ce4eb7e6f35caf8ff83ac71d340880433fc53971e5678e25e`.
- Scope controls: quadratic self-dependency yields unbounded degree; the signed shear has bounded degree despite cancellation, outside the nonnegative criterion.

## AuditP033

Recorded native audit SHA-256: `4bbdd1e797c358b56bfca87c99ae5fd3ca96134da07cb899dff0b5be4c3175ac`.

```text
'PositiveQuadratic.Support.bounded_iff_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.Support.bounded_degree_sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.Support.bounded_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.totalDegree_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.coordinates_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_bounded_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_bounded_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.weight_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.weight_one_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.square_weight_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_eq_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_relation_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_identity_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_identity_of_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_degree_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_bound_and_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_plenary_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_exact_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.signed_iterate_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.signed_shear_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AuditRank

Recorded native audit SHA-256: `ca6aabd3d6033101039b37a3499273d2dea20d6daaa106cce65d9c89c50b0b37`.

```text
'PositiveQuadratic.chain_principal_twos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_rank_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_rank_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.polynomial_relation_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.bounded_of_monic_train_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_sharp_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.original_9_3_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.sharp_with_exact_principal_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_no_monic_train' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and independent external checker runs have not been performed.
