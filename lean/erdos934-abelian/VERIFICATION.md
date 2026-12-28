# Native verification

- Lean: 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Actual accepted local source modules: 169; independent audit exit 0.
- Critical finite abelian groups: 26. Exact rejection witness list
  definitions: 471; rows: 33,112.
- Native kernel proof checks use `rfl` and `decide` and prove both the
  rejection implication and complete normalized-key enumeration.
- Controls: one stored rejection witness accepted, zero-target
  witness and missing first normalized key rejected.
- Exact source archive SHA-256: `bb319cb390649adcefafe9765c66b97605e3bf23406234136e5fe8ab11ed893a`.
- Full historical archive SHA-256: `ba916b2e532a3206095bc3604f11bcbaad3cf4f99c19a2cc89eb709e28d8c1da`.
- Historical receipt SHA-256: `ad991be39391f4b251c764f617688f358c45ee48d61a99cfa5e5f72a85c5f485`.
- Independent audit log SHA-256: `b91ca3c7fbd590235c281aff28b61700c71efcda0f95838ec285c92c9b980d3c`.
- Public `SHA256SUMS` digest: `66db5762c042874f68506539794cc0c504a535df75627ca6154081e9a25bb666`.

Independent native `#print axioms` output (17 declarations):

```text
'Erdos934.AbelianSix.abelian4_order_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.abelian4_edge_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.abelian4_maximizers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.rep21A_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.rep21B_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.degree4_representatives_noniso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.abelian6_order_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.abelian6_edge_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.abelian6_maximizers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.repA_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.repB_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.two_representatives_noniso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.fastRows3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.keysFromList3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.ProofData.cyclic3_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.ProofData.noncyclic3_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos934.AbelianSix.ProofData.cyclic2_critical' depends on axioms: [propext, Classical.choice, Quot.sound]
```
A fresh public-repository replay, external checker replay and Lean 4.38
requalification have not been run for this exact source closure.
