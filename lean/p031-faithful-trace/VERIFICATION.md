# Native verification

- Lean: 4.38.0-rc2, `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`.
- Mathlib: `b7808c32e98265187e4a9da8ff7380cebbf94efc`.
- Q5.1: 13 modules (4 prior accepted and 9 new), independent native
  import checks 19 declarations and two semantic negative controls.
- Q5.2: 7 further modules, 31 independent axiom checks (one base
  declaration and 30 incremental), five semantic controls.
- All audited declarations depend only on the three usual Lean axioms.
- Source manifest SHA-256: `cd70f94947401e002f0b7a8d8101416f2441293bc82352b045c1e902a93f977b`.
- Q5.1 source archive: `c9788d4083b15a05c2b09ec785b220ee6c7c3010fb20918b979152791be4e306`; full verification: `4ca368517500c52b2d15146dac4cd8cad57b1824d1e000761673e08f95b473e5`;
  historical receipt: `318965bcc3348f18d24e157dfe1032299539b1858d1a2ec5972fe2f2d2f5d548`; native audit log: `1a56de26787338ef874e8abb1dc61b122cf04f2d82d0972b793303dc6fe0861b`.
- Q5.2 source archive: `6aa886f531843226998a3e1939772de87be4f37f28eeebed0584f2d2ccec47ea`; full verification: `749319f6226dc784f956efe336a113f89f58faf03ee2cc8939fe10c3fb215387`;
  historical receipt: `2aef0b39c046d63faba1d9d8ab5fcb6faff2f683c7b3027523c6991c666e4e94`; native audit log: `970510a121e4d08b1e7bcd08524b3ced6d4a04ebd3a3c397a789567754b1ecc3`.
- Q5.1 terminal source: `ab98365f48ffd88cb83ff1a5cb6b6fc75cc909cbf5c9b93a00c190c4cce83896`.
- Q5.2 terminal source: `22ad0ccb1e5c480c8a12663d446e5bd4fa5eaa7df2a4b3a844272dc4bec2675f`.

Q5.1 independent native axiom audit:

```text
'WeaverTrace.traceSubmodule_eq_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.monoTrace_eq_normalizationConductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.finite_overring_of_nonzero_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.dedekind_normalization_of_nonzero_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.conductor_le_trace_of_nonzero_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.exists_nonzero_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.conductor_le_trace_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.torsionFree_trace_eq_normalizationConductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.maximalIdeal_le_radical_span_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.torsionFree_of_regular_in_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.regular_list_length_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.depth_one_iff_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.faithfulMCM_eq_torsionFree_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.weaver_question_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.paperTraceFamily_eq_faithfulMCM' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.original_weaver_question_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.original_conductor_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.zero_module_does_not_contain_self_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.trivial_module_not_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Q5.2 independent native axiom audit:

```text
'WeaverTrace.original_weaver_question_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.colength_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.colength_finite_of_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.maximalIdeal_pow_le_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.quotientHS_eventually_colength' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.pow_smul_eq_bot_of_height_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.maximalIdeal_pow_le_of_colength_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.maximalIdeal_pow_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.dim_one_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.trace_nonzero_of_finite_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.normalization_finite_iff_conductor_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_all_traces_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_conductor_is_trace_iff_finite_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_all_trace_colengths_and_HS_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_max_achieved_by_faithful_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_unbounded_of_nonfinite_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_finite_bound_iff_finite_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.quotientHS_eq_actual_module_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_no_greatest_of_nonfinite_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_greatest_exists_iff_finite_normalization' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_zero_ideal_colength_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_unit_ideal_colength_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_unit_ideal_HS_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.hsConstant_iff_colength' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.hsConstant_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_HS_max_attained_by_ftr' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_HS_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_one_dimensional_HS_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_monogenic_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_zero_ideal_has_no_HS_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeaverTrace.q52_ftr_no_HS_constant_if_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-repository replay and external independent checker runs
have not been performed for this exact source projection.
