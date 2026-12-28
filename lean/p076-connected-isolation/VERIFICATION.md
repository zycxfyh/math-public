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
