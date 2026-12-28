# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- All 54 ordered modules accepted; 12 ordinary/announced certificate
  cases, 4,126 lower records, 4,260 checked records including
  repeated valid padding, 213 twenty-record tiles. Upper trees
  checked against the entire native permutation listing.
- Independent table import exit 0, 4.5077931 s, 37 standard-only
  axiom reports, five controls (four rejecting, one accepting).
  Legal-path import exit 0, 2.999217 s, six additional standard-only
  reports. Combined 43 reports.
- Original source archive SHA-256: `27344cc82a5fc113537109956f0e564748891495fc780d5bb0768b37b44ad8e4`.
- Full verification archive SHA-256: `8d0221d68ffb9b6321bc8e6d58fe2dc677aa19dbd40347af737eee8d373770d0`.
- Original source manifest SHA-256: `641231d64db634b6ff5525a2b8cdf70cae5cf1aca902f4d92b6a8d673c4d96fd`.
- Public source manifest SHA-256: `6d7f7cbdae30cc770fe7d9c356c6649ee0e3dcfa4a637c8c75832a52a0f778b9`.
- Native table audit SHA-256: `78ab937b03e1ab3716ed2749362193a8229e632fa0948467e5e27143d02ad125`.
- Legal-path proof audit SHA-256: `cc18bd20509fb28475e672f2ff00c42c7cd7767d7d8df7a57f48aa8f0d3228e3`.

```text
'MatchingCount.lower_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.lower_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.pair_count_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.lower_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.all_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.orders_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.upper_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.exact_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.exact_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.exact_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N2K1Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N4K1Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N4K2R0exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N4K2R1exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N4K2Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K1Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K2R0exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K2R1exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K2Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K3R0exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K3R1exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.N6K3Uexact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.announced_n2_k1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.announced_n4_k1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.announced_n6_k1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n2_k1_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n4_k1_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n4_k2_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_k1_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_k2_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_k3_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.control_not_pair_symmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.control_wrong_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.control_missing_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.control_cycle_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.control_pair_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.actualCost_le_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.truncate_correct_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.exact_path_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_median_unannounced_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_median_match_r0_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.n6_median_match_r1_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and external checker runs have not
been performed.
