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
- Uniform receipt SHA-256 `19837f9f0b6834bcd4f007b9921bd07352be3247a3fe907bca2de4a85790adb8`; archive manifest SHA-256
  `4f917bee980c14ca8206a178af251f1ebd3acccc536588a40364b29031b3f027`; final native independent audit SHA-256
  `c1d075c2a144038c71076643c1f1729db25dcb9c1cfc30bf3dbb6f813ce8ded6`.
- Variable full verified archive SHA-256 `17e0ba7b305794e16e88cac1904689f8f71fff2c4ef5bdc3e8dbd87db6e6c4f6`.
- Variable receipt SHA-256 `2d40af8d9a31874692063b7a3da24782a8adee072ad00072ce546b6282811e4e`; archive manifest SHA-256
  `cbe74fecf1719f85d25d75aea2e053f0462cfe0773ca1068c4efdd27b4ccd717`; final native independent audit SHA-256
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

## General large-edge-threshold optimum (r >= 2)

Four additional exact-source modules, all accepted natively under the same pin; 23 predecessor objects were hash-verified and reused. Three actual red diagnostic attempts were retained. Successful compiler time 14.466 s; peak RSS 979.7 MiB. The original source comments describing a candidate are retained byte-for-byte; the actual qualification supersedes that status.

- Full verified archive SHA-256 `564a6f156a9d914093974c9f3e0a8a67fa0331a0a648802442e9f3ad74c736b2`.
- Native receipt SHA-256 `8d972bcf67ba75df44e83d4a914d0f4634d8e253827d5829fb75fd446adacbea`; archive manifest SHA-256 `a5fb7eb51284e20cb847576392b36421f31f324f538026f41d26c9c72843ade3`.
- Native independent final import log SHA-256 `185f86453d08b24fb9bd7f7fb854417d0da10a00d20820d69832f45350a1511d`.
- Exact four-source increment archive SHA-256 `3eeff8bda664328976b2f479cd8681b279a250d82f92b3d894df8ba6956eef7b`.
- Combined 27-source manifest SHA-256 `be14d6ffd48305803bada5c6fda42a2fb6560e9c5fc0505f8e38060493d75570`.
- 23 actual axiom reports, including rechecked declarations; all standard three axioms. The independent final import prints eight named statements. Native controls include exact r=2 order 15 and rejection of 14, high q, high r, the earlier special case, and an excluded low-threshold extension.

```text
'BlockIsolation.Variable.capacity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.balancedCapacity_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.balanced_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.balanced_each_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.connectorMinimum_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.general_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.general_actual_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.general_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.r2_least_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.r2_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.general_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.high_q_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.high_r_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.special_least_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.low_l_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.original_high_edge_family_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.general_actual_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.r2_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.r2_wrong_order_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.high_q_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.high_r_actual_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.special_least_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.low_l_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact least orders and connectivity apply to the specified heterogeneous graph family only, for q >= 2, r >= 2, l >= 2r-2. Fresh public-checkout replay and external checker qualification remain unperformed.

## Low-edge and fixed-total exact minima

Five additional exact source modules accepted natively; 27 predecessor objects hash-verified and reused. Three actual diagnostic failures retained; successful compiler time 20.044 s, peak RSS 986.81 MiB. The actual two local optimum formulas, many-block attainment gate, small fixed-total balanced equality, and fixed-total strict imbalance counterexample are within the explicit family only.

- Full verified archive SHA-256 `1395a3218a6b8c78cd74e21555c13961322c4dc3c77ef8223a03c59e80c5c14f`.
- Native receipt SHA-256 `da91adcb13c9cb22c859f605acf67496f1510c423e1ae7f8a8fdda2471ce2370`; archive manifest SHA-256 `7f6f4c893d7326ee580a9e5e0caca63896ddb80f33ba088a99ab221fbfa9cc3c`.
- Independent native audit log SHA-256 `1fe090fbc45dc0baba0cd89f2f8b1d30ca3c4ffe6c6adcf10e1898430c9f8437`.
- Exact five-source increment SHA-256 `00d09de8db8b62ddb5601b5ad2b2eee382c9c1400f9404408d18d110936a1021`.
- Combined 32-source manifest SHA-256 `0cbc71dffcb8e45c1338a7bd3d13adcbd283aae637a882c21df0364446c2cd97`.
- 31 actual standard-axiom reports (including rechecks); independent final import reports 15 declarations.

```text
'BlockIsolation.Variable.fixed_support_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_support_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_pair_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_order_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_actual_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.abundant_blocks_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.ceil_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.small_balanced_support_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.balanced_fixed_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.small_fixed_total_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_counter_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_6_least17' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.balanced_total_6_least18' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_balance_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.global_counter_parameters_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_pair_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_support_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_support_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.local_actual_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.abundant_blocks_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.small_fixed_balanced_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_under4_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_4_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_5_minima' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_counter_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.fixed_total_balance_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.global_counter_parameters_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.abundant_low_example24' depends on axioms: [propext, Classical.choice, Quot.sound]
'BlockIsolation.Variable.abundant_active_floor_example340' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The many-block construction guarantees edge threshold at least l, not always exactly l. Fixed-total imbalance at q=2,r=4,l=4,T=6 (least 17 vs balanced 18) is not a failure of global balancing: global least order 16 is attained at T=4. No unrestricted sharp upper bound or all-low-edge closed formula is established. Fresh public-checkout replay and external checker remain unperformed.
