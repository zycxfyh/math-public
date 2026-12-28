# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- 26 qualified source modules and independent import; 536 checked
  planes, 65,536 checked target certificates in 256 subintervals
  and 16 groups.
- 44 independent audit reports depend only on the usual three Lean
  axioms or a subset; six semantic controls (valid singleton,
  empty target, zero normal, wrong target, missing coverage,
  missing-singleton lower).
- Native independent import: 5.225 s.
- Source archive: `d1505425ad59dfb99778e84423fa9f2070bc2112d990baccca083812a9e58254`; full verification: `1e31725d07ef80d9de1efa24dca802ef92f4172d314326644eb32172203e92e1`.
- Source manifest SHA-256: `e7c575e4afb5a787576eaa44dc73e4d8fd796d1c17b4a0687b79a1dfefac93a5`.
- OriginalCover4.lean SHA-256: `dde5009478e3fe6c914fb0560a8870f5d13a7e2b09db94c3825ca7b0ee2ebf2c`.
- Original native audit SHA-256: `867441d81ead42adea4db248918c3aab6bb74f3b81021f9bbb3efab5278d7f07`.

```text
'CubeCover4.vertexBits_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.realPoint_surjective_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.realPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.planeMask_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.lookup_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.getPlanes_nz' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.getPlanes_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.range_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.actualTable_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.probeBlockCheck' depends on axioms: [propext, Classical.choice]
'CubeCover4.certifiedRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.joinRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup00' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup01' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup02' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup03' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup04' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup05' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup06' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup07' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup08' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup09' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup10' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup11' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup12' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup13' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup14' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.coveredGroup15' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.all_masks' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.exactCover_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.no_short_real_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.ec4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.needs_four_iff_missing_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.cover_semantic_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.original_ec4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.original_needs_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.control_valid_singleton' depends on axioms: [propext, Classical.choice]
'CubeCover4.control_wrong_target' depends on axioms: [propext, Classical.choice]
'CubeCover4.control_empty_missing' depends on axioms: [propext, Classical.choice]
'CubeCover4.control_zero_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeCover4.control_empty_target' depends on axioms: [propext, Classical.choice]
'CubeCover4.control_three_missing_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and independent external checker runs
have not been performed.
