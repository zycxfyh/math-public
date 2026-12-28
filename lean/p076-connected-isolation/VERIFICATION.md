# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- Ten actual modules including independent import, 32 standard-only
  axiom reports (audit wall time 4.5059181 s), four exact numeric
  controls. All symbolic native graph proofs.
- Source archive SHA-256: `a0b1616eaaf115ffedcb8d0023d9b4691ab3d098908c55bdc5ee9d563ff93785`.
- Full verification SHA-256: `7c03ad85f9d709c7b4b6ab4412d78c16b0cfdfe1d0ef787812a80b3bdbe6a45b`.
- Source manifest SHA-256: `fc9605b382fa055b5636239c8ec0306ba5191cca86be85d97a0f0e1ceb6ed7ef`.
- Native audit SHA-256: `3761ea5bcfdc52439e1fca1a6824f30c0ee3aa1507e44ce3bb81b59dcf13bc3b`.

```text
'BlockIsolation.privateSet_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.privateSet_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.selects_U' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.block_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.isolation_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.chosen_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.chosen_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.exact_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.clique_reach_after_delete' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.bridge_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.total_native_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.exact_native_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.supports_disconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_not_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.bridge_disconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_not_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_family_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_family_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_family_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_family_all_l' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.square_edge_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.square_capacity_minimum_connector_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_not_above_private_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.large_connectivity_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.capacity_minimum_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.square_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.large_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and second independent checker runs
have not been performed.


## Exact uniform and heterogeneous parameter extensions

- The previous ten-module native qualification is retained byte-for-byte.
- Five exact-uniform modules, eight heterogeneous/optimum modules:
  both added stages passed actual native kernel compilation and independent
  final imports using the same Lean and Mathlib pin. 30 + 38 axiom
  reports (including rechecked declarations) use the standard three axioms
  or a subset; one arithmetic control is axiom-free.
- Previous attempted red receipts were retained in the verified archives:
  three uniform and seven heterogeneous. No solver, new model or external
  proof checker was used.
- Uniform full verified archive SHA-256 `44bc165c4d860422ed432bc53f565438507e620381ec187d2c2e19e8994b1c02`.
- Uniform receipt SHA-256 `VERIFIED-SHA256SUMS.txt`; archive manifest SHA-256
  `5`; final native independent audit SHA-256
  `c1d075c2a144038c71076643c1f1729db25dcb9c1cfc30bf3dbb6f813ce8ded6`.
- Variable full verified archive SHA-256 `17e0ba7b305794e16e88cac1904689f8f71fff2c4ef5bdc3e8dbd87db6e6c4f6`.
- Variable receipt SHA-256 `VARIABLE-VERIFIED-SHA256SUMS.txt`; archive manifest SHA-256
  `8`; final native independent audit SHA-256
  `e4be7b8a1c83b729ed08c051f837aa61f004014becad73c4e1c45df2ea044636`.
- Exact 13-source increment (source-only projection of both native
  verified archives) SHA-256 `96e67fb8b633786af2cacfecc415b2f06146909444dd32960ee1aede647bc3d4`.
- Public combined 23-source manifest SHA-256 `df49451c5a9418b69a1dd3823afdb5c17a102b10f258c5ff81613c9d2f0b087b`.
- The heterogeneous eight-module successful compiler time was 28.187 s,
  peak RSS 971.53 MiB. Existing native base objects were reused.

```text
'BlockIsolation.crossPairs_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.crossPairs_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.cross_product_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.core_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.supportStar_disjoint_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.core_reachable_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_connected_exact_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.connector_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.wholeBlockCut_disconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_connected_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_connected_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.edge_connected_iff_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.vertex_connected_iff_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.simultaneous_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.bridge_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.private_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.group_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.minimal_blocks_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.actual_edge_constraints' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.small_q_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.connector_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.capacity_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.exact_uniform_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.simultaneous_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.small_q_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.connector_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.bridge_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.private_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.group_regime_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.minimal_blocks_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.variable_connector_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.raised_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.variable_feasible_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.variable_order_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.variable_parameter_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.uniform_actual_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.uniform_actual_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.uniform_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.variable_parameter_savings' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.parameter_small_control' does not depend on any axioms
'BlockIsolation.Variable.order_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.coreSet_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.groupC_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.exact_isolation' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.vertex_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.vertex_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.bridge_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.core_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.edge_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.bridge_disconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.private_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.connector_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.group_disconnect' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.exact_variable_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.actual_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.raised_actual_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.actual_variable_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.actual_small_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.exact_variable_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.raised_actual_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.exact_native_order_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.exact_native_small_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.actual_variable_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.actual_small_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.uniform_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.exact_uniform_original' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact formulas and attained optimal orders concern the explicit
constituent graph families, not arbitrary graphs of prescribed
connectivity. Fresh replay in the public checkout and alternative
external checker runs are not part of this recorded qualification.
