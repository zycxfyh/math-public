# Native verification: six-symbol instance

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b),
  Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- 105-module import closure: 103 new verified source modules and the
  two byte-identical [previous](../UlamCore.lean)
  [core modules](../UlamCheck.lean). The public source projection does
  not commit a second copy of the core.
- 34 paused modules reused, 69 resumed modules accepted; one earlier
  failed attempt recorded. Resume elapsed 317.822 s, peak 1222 MiB.
- 9,185 certificate-prefix nodes, 44 shards, 228 checked join declarations.
- Final independent native imports report 13 standard/subset axiom results,
  including four rejecting controls.
- Source-only archive SHA-256: e8f140bfa3baed8cf1265f2fda1ee64c92b89e1b62794318c9d8228cc9d8c117.
- Full qualification archive SHA-256: ee2c36b16f119d4d94d983c3577e349520871a74ed33e7b5af386aa9a6f647a8.
- Qualification receipt SHA-256: 5ec6d3af5a72b2efc3c7b145102b6ca997caac7927047cc8c0b7d3ac4a9aecc8.
- Original accepted-source manifest SHA-256: 1651725c4c72478a5c915f7b7eff51a21d42b591fc5bc13ba07c8252d81d706c.
- Public source-closure manifest SHA-256: 58f75e21f8a3f11e00f4a5ab2ec6696f3854ecaad401e914198d5eebd8926d9b.
- Final native audit log SHA-256s:
  1c8bbb0d54751610f6c148303fa63bdb3c48d712aa8b5c55a620897596858fc3 and
  d21ed2a8aca74fce02a88f76fb54e03a19441e64fee0b268f6e6d9717d24d7b6.

```text
'UlamSix.original_nonlifted_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.original_nonlifted_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.original_catalogue_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.containing_id_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.original_four_exact_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.original_global_extremizer_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.original_orbit_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.native_row_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamSix.reject_root_missing_branch' depends on axioms: [propext, Classical.choice]
'UlamSix.reject_empty_coloring' depends on axioms: [propext, Classical.choice]
'UlamSix.reject_missing_cover' depends on axioms: [propext, Classical.choice]
'UlamSix.reject_adjacent_same_color' depends on axioms: [propext, Classical.choice]
'UlamSix.original_every_orbit_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The historical native qualification covers the exact 105 sources.
The shared-parent replay driver is a source projection with separate
temporary build output; a fresh public-checkout replay and an external
alternative checker have not been performed.
