# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- All 56 source modules accepted, including 35 certificate shards,
  12 adjacency groups and the independent import.
- All 120 permutations and 120 x 120 adjacency entries; 6,837
  certificate nodes: 3,418 binary branches, 3,258 coloring leaves and
  161 cylinder leaves. 311 group theorems.
- Independent native audit exit 0, 3.4767924 s, 20 axiom reports
  (standard three or subsets), four controls (three rejecting, one accepting).
- Original source archive SHA-256: `23dfc0f5b61f81e4c9c5a974271e96338046dcc4a69ae8b4a27da0b03944e8c4`.
- Full verification archive SHA-256: `cf211c51ade4971adc4bbb42d7bd8a1f249bc70b683652c4e79a93974b01e3e4`.
- Original source manifest SHA-256:
  `2eb0048831e64069d6f8015b9d48d86cfa62f77596957a7de6e97909d822b54e`.
- Public source manifest SHA-256: `6b5db6e017d7d5c35775f9e48162ada7d4a19bf0654790f63f7be2d787121f49`.
- Native audit SHA-256: `2e833cc6e4fd3f5745d6c94c5bfc91d4a01d9a180744a5ff21dd48f8b5bbc3f8`.

```text
'UlamFive.group_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.ck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.branch_goal' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.perm_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.perm_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.adj_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.root_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_five_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.witness_not_cyl' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.ballMismatch_correct' depends on axioms: [propext, Quot.sound]
'UlamFive.original_five_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.lcs_symbols' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.near2_lcs' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.near1_lcs' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_nonlifted_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_nonlifted_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.control_adjacent_not_independent' depends on axioms: [propext, Classical.choice]
'UlamFive.control_missing_coverage' depends on axioms: [propext, Classical.choice]
'UlamFive.control_invalid_cylinder' depends on axioms: [propext, Classical.choice]
'UlamFive.control_empty_coloring' depends on axioms: [propext, Classical.choice]
```

Fresh public-checkout replay and second independent checker runs
have not been performed.

## Complete finite classification increment

The original 56 proof modules remain byte-identical. All 21
incremental modules were accepted by the same native pinned kernel,
including the independent import (exit 0, 3.806643 s). There are
13 new certificate shards and 89 group theorems: 1,431 nodes,
715 branches, 483 coloring leaves and 233 cover leaves.
The exact 27 identity-containing rows are valid, distinct and
outside radius-one balls (which have size 17). Native relabeling
and invariant distinguish exactly four classes; a symbolic
incidence count gives 180 total and respective orbit sizes
20,120,20,20.

- 26 independent standard-only axiom reports and two rejecting
  controls for this increment; 46 reports across the two audits.
- Source archive SHA-256: `24f91bf5e71cea2771c63b1d77df2246f6e7907c221d569e09b8a86bb255a967`.
- Full qualification archive SHA-256: `2ff428b9e2d6241150743a9a555a5d979a8684d9f7cbc3e901e0888a82c9b1f2`.
- Original incremental source manifest SHA-256:
  `15d85824b65b701f0856033e622a360f899228bfcc277c89abd93146cfdfbf28`.
- Current combined public source manifest SHA-256: `127082b73042bec2000fc34d0ade4b9a07b8034787251959de564c32addf79fc`.
- Native incremental audit SHA-256: `33778c9004d21ea10489cbc7aae29ec7b81cb2c1fcdb6dc9c5189ccd66128efd`.

```text
'UlamFive.aug_cover_members' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.spread_cover' depends on axioms: [propext, Quot.sound]
'UlamFive.root_classified' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.indexed_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_catalogue_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.native_row_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.distinct_row_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.row_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.scores_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.score_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.representatives_inequivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.representatives_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_four_exact_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.native_rows_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.identity_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.containing_id_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.containing_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.incidence_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_global_extremizer_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.norm_count_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.orbit_incidence_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_orbit_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.original_all_orbit_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.control_different_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
'UlamFive.control_class_wrong_cover' depends on axioms: [propext, Classical.choice]
```
