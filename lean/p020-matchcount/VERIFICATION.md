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


## Exact rank-two selection under the announcement r=1

The six new source modules passed native kernel checks with the same
Lean 4.38.0-rc2 and Mathlib pin, reusing the 54 existing verified
modules. There were two retained failed attempts; final observed
validation time 24.619 s, peak RSS 904 MiB. Ten actual standard-axiom
reports include the independent consistency audit and the
ordered top-two output theorem.

- Base source-only SHA-256 `27344cc82a5fc113537109956f0e564748891495fc780d5bb0768b37b44ad8e4`.
- Increment source-only SHA-256 `c616b78e60227a5009e412067641e485c0c84954f9f2be530e90d1a7ecd31d2e`.
- Increment full verification archive SHA-256 `86fad4f0279b397ac7442c5aa7febdb0126134399029a741b34dc093c050f007`.
- Exact final receipt SHA-256 `4060401a8fd7afe4a7c51a1e49359fa1ef9e75c27eaaa4bbca93ae8493eb0c04`.
- Accepted-source manifest SHA-256 `07668781502fe5968ac2161ee85e82cc276f8c1ad6c70a18dd9925798a914a7f`.
- Public combined source manifest SHA-256 `0a28bb075be00a6176d5abb001f88eebb56329dfe8134a298b600caf977d54fb`.
- Actual audit log SHA-256s:
  `7da5bec8a7447871e84837dba2d0ecbfa20a9818b553dc8f18e6d0b0122d9a29` and
  `bcee3213ad6b8801fa0630e2234dcce600ec19a547a47f3e878be7f475a14ba7`.

```text
'MatchingCount.RankTwo.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.baseline_path_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.arbitrary_rank2_ann1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.arbitrary_rank2_ann1_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.move_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.swap_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.native_boundary_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.existing_n4_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.existing_n6_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.ordered_top2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For all m≥2 in the original domain (and m=1 as a native boundary),
given the rank k=2 and announced one matched pair among the two
smallest labels, exact worst legal-path comparison count is m.
The ordered top-two variant has the same exact count. No bound for
the maximum over announcements or general asymptotic conjecture is
asserted. Fresh public-checkout replay has not been performed.

## Rank-two selection under announcement r=0

Four new modules passed native kernel qualification under the same pin, reusing the preceding 60 sources. Four diagnostic failures were retained. Successful compiler time 24.609 s, peak RSS 899 MiB. The independent native audit reports twelve declarations, all depending only on the standard three axioms.

- Exact four-source increment archive SHA-256 `1ec71b3d12f7d304ec832a7d4cb95e75beea38954e3e2a460e2af348c875e4b9`.
- Full verification archive SHA-256 `0d3bdd5ac7435cc9e5ca3deb3d9d75c25b7493f6bb131f8d898e52f9ba94f4c9`; receipt SHA-256 `23a4502d87bf5805cd242aef392be032af04145981d10169afde05d540de6ccc`.
- Increment accepted-source manifest SHA-256 `3ac64f7344e3803570c9aba2740d69cb5c9d86968d736ac98705da4532f24786`.
- Combined 64-source manifest SHA-256 `81bffdb3eb447a395d3f3b26ea5960723c036463c8d01ebe5e47500a7765d2fb`.
- Native independent audit SHA-256 `497ca4649bba8a870307556cd990f02ff240c37615fc501b75d0a3c41360828d`.

```text
'MatchingCount.RankTwo.AnnZero.baseline_legal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.insert_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.insert_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.switched_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.switched_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.baseline_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.rank2_ann0_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.feasible_path_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ordered_baseline_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.min_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.upper_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.m2_baseline_control' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For every m>=2, when the two smallest keys are in different matched pairs (r=0), any correct comparison tree has a feasible input path of cost at least 2m-2, including ordered top-two output. The native upper reduction constructs a correct tree of height at most m+smallHeight(t) from any valid second-selector t on the m pair minima. A numeric classical tournament upper bound can be deduced mathematically from a suitable selector, but that selector and its numeric height bound are not independently Lean-verified in this increment. Exact r=0 complexity, worst announcement and the general asymptotic conjecture remain open. No fresh public-checkout replay is claimed.

## Exact rank-two announcement-zero continuation

Eleven new source modules passed native qualification under the same pin, reusing the 64 prior modules. Nine actual red attempts are retained separately; 30 axiom reports from final successful native builds depend only on the three standard axioms or subsets. Six reports in the independent final import check both exact formulations, lower, upper and m=2,3 controls. Actual cumulative qualified-run compiler time 63.786 s and peak RSS 931 MiB. Source comments using the earlier candidate names are retained byte-for-byte; the accepted final receipt supersedes candidate status.

- Exact eleven-source increment SHA-256 `0efae3b257ede67f6efffa52b31614d9fae7f93a9e5bb69000377002c724a113`.
- Full verified archive SHA-256 `15218b8f3e37896d55c894eaae963bfd716922272ac225aed386dacb29fe1150`; receipt SHA-256 `7ec4b637c75491e3aafa8e38135045a9d7d4f09320d43334c19dfbe2ab85d8ee`.
- Accepted-source manifest SHA-256 `862e0c62e9dace0fa1e34a310f41479d794cc7a3b956775013f2dd7d3eea7ea5`.
- Combined 75-source manifest SHA-256 `6787e840f12c120acb834645e1af6db024dadb1aa10a7560c7e77c987c73a4c7`.
- Native independent import log SHA-256 `775387f92a88187ed1b2783111bf121850441ea14127a07932f3faf2d92d775c`.

```text
'MatchingCount.RankTwo.AnnZero.ExactCandidate.two_root_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.one_root_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.mate_roots_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.dirty_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.legal_clean_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.legal_roots_two_answers' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.short_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ambiguous_leaf_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.clean_only_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.prefix_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.initial_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.first_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.extra_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.self_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.certifiedStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.force_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_lower_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.tourney_eval' depends on axioms: [propext]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.tournament_second_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.balanced_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_paths' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_lower_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.balanced_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new native theorem `MatchingCount.RankTwo.AnnZero.ExactCandidate.exact_rank2_ann0_paths` proves PathExact for original selection at m>=2 and announcement zero, with exact cost 2m+d-2 where `LeastExponent m d` means d is the least natural exponent with m<=2^d. The native tournament upper and actual legal-path adversary lower are in this qualified increment. Native n=4 and n=6 controls give costs 3 and 6. This supersedes the previous unresolved exact r=0 selection statement; no native ordered top-two upper theorem for r=0 is asserted, and the original uniform Conjecture 7.3 is not resolved. Fresh public-checkout replay and external checker qualification remain unperformed.

## Exact ordered top-two announcement-zero continuation

Five new native modules (including independent final import) accepted under the same pin, reusing 75 previous modules. Actual one red diagnostic attempt retained; ten axiom reports from successful builds, all standard three; five independent final import reports. Actual wall qualification 16.986 s, worker time 21.165 s, peak single-worker RSS 915 MiB/combined 1774 MiB, minimum available 4753 MiB.

- Exact five-source increment SHA-256 `a9b6c81859cf5efda1a993d031b6455f6ac7126b120c6d682b2dc357a8626616`.
- Full native qualification archive SHA-256 `45b9e00a8c6d4e55ce12864ca07c4554814dd13cf0dac01aafee848bd55bc288`; receipt SHA-256 `42954e6d248438b4c884e9ea99d925f4a1e56f329c1c8dd6508e8a9a5e35849e`.
- Accepted incremental source manifest SHA-256 `55835fd8c787397a9e42611b8e31de09a50bfdfffe6a6b13038ad06be3486c0a`.
- Combined 80-module source manifest SHA-256 `c0e2e8dd3840375ae4b153694bedf47e7c4042dfebf82552082737af49de29f3`.
- Native independent final import SHA-256 `ca6b302c3924e603321b479c18b30bc3fb95168315bc2574f506010fe97979b3`.

```text
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_upper_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_second_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_second_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_upper_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The accepted `MatchingCount.RankTwo.AnnZero.ExactCandidate.ordered_rank2_ann0_exact` now verifies the ordered first-and-second output itself at m>=2, announcement zero, with exact worst legal-path cost 2m+d-2 for the least exponent d satisfying m<=2^d. Projection to the second output preserves comparison count and gives the native lower bound; the pair-minimum tournament is lifted to native correct ordered output for the upper. Native m=2,3 controls give 3,6. This supersedes the prior ordered-output paper-only qualification. The general uniform Conjecture 7.3 over all target ranks remains unresolved. Fresh public-checkout replay and other checker not run.

## Ordinary and worst-announcement rank-two exact native counts

5 native modules, 80 predecessor modules reused, 2 red diagnostic attempts retained. Actual qualification wall 19.404 s, worker time 28.57 s, peak single 918 MiB, combined 1818 MiB. 11 actual accepted-build reports using standard axioms or subsets.

- Source-only archive SHA-256 `e1ebe9f974c5edf0401735de075a3c8a9b34fe2398bbc3b543ced768a6f4b389`.
- Full qualifier archive SHA-256 `569082aedcbd5d3e3b2c38a73f8ea82ead86b46a0fc133f837ee2215c7995eb8`; receipt SHA-256 `a0ff29ac4bfa312ebdec5ab30ad5d630b0bb3aa836582355d7b5a69e09be5e32`.
- Accepted-source manifest SHA-256 `4a9e1fe87f3a0c58645c81769df2c681783fe4c274e50e68dc1ab13c7081128f`.
- Native independent import SHA-256 `c60de0b5245e19b46bf60c6a864541e77f376e798219ed666fe2f4284b7014e3`.

```text
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_short_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_exact_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_rank2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.worst_rank2_announcement_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.worst_rank2_announcement_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_rank2_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_exact_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.RankTwo.AnnZero.ExactCandidate.ordinary_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'ordinary_control_m2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ordinary_control_m3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## General full-pair announcement conditional selector sandwich

8 native modules, 85 predecessor modules reused, 7 red diagnostic attempts retained. Actual qualification wall 46.865 s, worker time 56.279 s, peak single 944 MiB, combined 1822 MiB. 15 actual accepted-build reports using standard axioms or subsets.

- Source-only archive SHA-256 `904b0937c3550e56e3d235abd3babff670719a32dee23c90459421da31fd1099`.
- Full qualifier archive SHA-256 `2ca9ca5545857dd88c59b0ad0544edf42d7bab1b9f850afe202623d89af48d8c`; receipt SHA-256 `5398707fe90072b426a3bc35d5e97937ac59f0c6c58e3a2bd86ae4c5cffbbcef`.
- Accepted-source manifest SHA-256 `e18a2ea93c7a439d69bbaf4612f24d7b4b1c0c83fe66cd946601bff3e0890f09`.
- Native independent import SHA-256 `4589fbc24d0e3b683225b8c21bb0fae04ed47cf1d5b0c2a96b04cb1d2851f96c`.

```text
'MatchingCount.FullPair.block_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_lower_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.top_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_upper_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.before_set_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.annotate_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_selector_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.before_set_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_selector_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.full_pair_lower_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.rep_second_even_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MatchingCount.FullPair.eight_key_full_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Combined 93-module source manifest SHA-256 `d8b1fdfdaafa57036727f7d148e85aba47ca3266d65216fb00f055575dc70f14`.

For m>=2 and d least natural exponent m<=2^d, ordinary second selection exact cost 2m+d-1, announcement zero exact 2m+d-2, announcement one exact m; the native theorem also proves max(2m+d-2,m)+1=2m+d-1. The original worst-announcement rank-two saving is therefore exactly one. The ordinary classical second-selection theorem is native in this increment and is not claimed novel.

For the full-pair announcement at rank k=2r<=m, r>0, if ordinary r-th selection of m representatives has native exact legal-path cost C (`RepPathExact`), the actual original announced rank-2r selection cost lies between C+1 and C+r inclusive. This is a conditional upper and lower sandwich, not an exact count for r>1. Native eight-key control m=4,r=2 gives only 5..6. The proof includes fixation of the selected top set at any correct leaf and lower compression of contiguous pair orders; the upper uses representative selection plus r within-pair comparisons. Both final imports are native, not an independent other kernel. General original uniform Conjecture 7.3 remains unresolved. No fresh public replay claimed.

## Strengthened full-pair announcement and exact rank four

Nine actual additional native modules, 93 prior source/object pairs matched (186 exact), 25 accepted standard-only axiom reports including 17 independent final import statements, plus negative import. Eight diagnostic red attempts; successful full qualification wall 171.921 s, worker CPU 64.734 s, peak combined RSS 1769 MiB.

For the constrained full-pair announcement r>=2, k=2r<=m, given exact ordinary representative rank-r cost C on m keys, the actual announced feasible-path cost is between C+2 and C+r. In particular r=2 gives exact rank-four cost C+2; the eight-key rank-four announcement-two case is exactly six. The two-discard lower construction preserves the top set when demoting, and the actual native path correctness/cost reductions are checked. For r>=3 the two bounds need not coincide and the general asymptotic conjecture remains open. No claim for arbitrary partial-pair announcements.

- Source-only archive SHA-256 `d0dbef80af6fe6e8c1e6855623eb9414827822d02f7fa1fa5c7c27640fbe6fad`, full `90e176e3cab11951097cddfc127ca8740f57215bbfc8cff4a8673805cec84dfa`, receipt `9c54864170b0234a25cd1596f2909df1cea6664c85eac618a05a595a65c4bacb`, source manifest `40dbc921159f6280b0c44852566fa52bf2d07b7d66b66e7a0b8204bbaa4528e1`, object manifest `0b890a5db20206e962f8301b16f4e8c39d8d747d02dab045bd4811c8a19a0a58`.
- Independent import SHA-256 `4fa036a6239769b1c26bbf942f32e37a2c469e89e04aaa3771f88a6cdb853e73`, negative import `11813ebac671214f3fdf9bd419587f35cdf76b3fedbbe5b17f17c536e59b00f4`.
- Combined 102-module source manifest `62336b9d58c0008804130c7887cf63771988f8dffb1d699aa718fbba262d2925`. Actual Lean 4.38.0-rc2 and exact Mathlib pin as before; no fresh public checkout replay.

## general-announcement-lower

For rank 1 <= k < 2m in the extended native model (in particular all original k <= m), there exists the feasible announcement r=floor((k-1)/2) such that every correct native tree has a legal path of comparison cost at least 2m-1 for odd k, and 2m-2 for even k. The native even-star certificate gives a single legal query word of length 2m-2; it is not a minimax upper bound. General conjecture and uniform upper remain open.

Actual 6 new sources, 102 prior source/object pairs matched (204 exact), 21 standard-only reports (16 final independent), 6 red attempts, wall 43.529 s. Source SHA c497072d9ab462f660e0c9741ba137ff4f3c80b6f9aa36b7c13b253c3a1ad45a, full SHA cce907a05a572357a69c3bca034ab5e55e13eafb6fba7c35022a9de358d85367, native receipt SHA b1e39675cf5750f6b8bb5f3213764a7b54a02c46b011975fbaa061d50c428c47, source manifest ee9bd7fcdbee1408e8560e3d2dfd9b8779da4901c25a672e6869b6b614fb268b, object manifest 73bc9bfb1acd83fea72870f6c7bdeafe202b9c155ee3d862783f954a6c8e2f07, prior fa3e9b5c8b1e2c8c4b1c066284066baf8e6edad25bcff87477388b8ad69e0535, independent log b777acb822548bd8b3df5de5ab2a1a529c63cf2737af024fd449ace758b427f8.

## ordinary-reversal

Outside the original lower-half rank range when m >= 2, native ordinary rank reversal and the unique penultimate announcement m-1 for m>=2: with d the least exponent m<=2^d, both the ordinary and uniquely announced second-largest (penultimate) selection have exact cost 2m+d-1, so saving is zero. The generic ordinary reversal is classical; arbitrary matching-announcement reversal is not claimed. Four-key exact 4 and crossed announcement orientation negative controls.

Actual 2 new sources, 108 prior source/object pairs matched (216 exact), 13 standard-only reports (9 final independent), 1 red attempts, wall 9.846 s. Source SHA 6582728d26863da06ffc48d0b63e3618bb07c127508c4afb98477d763db2ec1d, full SHA 39edc18c295cc16918168aff458e5bf7d8f49a330319211084ecc731524eee5f, native receipt SHA 2e9aa2f00d4df6855c782fb2559ae31e08bf5bdea448809a2c26f3f3079db109, source manifest 9bf02fc47bed438a17a6879bbcd19217d18abd7c04465f551d34e1a8fd58c8ed, object manifest 181a69723386a280866b500b6b1d005f37a1c573c47878d59e08f1e32e293b05, prior d0e3a4233c707045dc054f275115f22629396213455c61f4301287248fdff23a, independent log b765184ce5cb77592aca0aca94035ac1b98aa8164f387df63f706f2e477b68a3.

Combined source manifest bf48ddcb91d28af082dda1efd5e1d02813ac19a32f532372daa2d7fe8df367f0; 110 native sources and exact original 4.38.0-rc2 pin. Fresh public replay not performed.

## Conditional group-screening composition

For a partition of n labels into g nonempty disjoint groups covering all labels, each of size at most b, with 1<=k<=g and k<=n, a certified rank-k selector of cost C on the g group minima and certified rank-k selectors of cost D on restricted candidate sets of sizes s in [k,k*b] yield a genuine ordinary comparison tree of cost at most n-g+C+D. The k smallest keys all lie in the union of the k groups with smallest minima; the lifted comparison tree implements both selectors using actual labels. The interval-block result is conditional on an explicit LinearSelection L hypothesis and gives n-g+L*g+L*(k*b). The original unannounced comparison-tree interface is verified (extended ranks k<=2m, in particular the paper original k<=m). No unconditional BFPRT linear selection construction or general Conjecture 7.3 solution is claimed.

Actual seven new accepted sources, 110 prior source/object pairs matched (220 exact), 49 standard-only reports (24 final independent), 7 red attempts, wall 45.614 s. Source SHA bc1f864da4c5628dd0e41fcc3f0580ba4dac5219ac71f946682ba4c997b6a023, full SHA 7ee56a13549f28125ca6ade7761303df11795b3969475c55c9c441b39c4a6bd9, native receipt SHA 0d140d89d556517f5fac5ebaa7f8785ce5073d7099d07d65b71c9d053e8557b8, source manifest 4653ca3759cd9b80470286d211c1ca9e3390a1417c5b730d55e1a634d29e9a0b, object manifest 479eb7e1a4702366959e6489b098df33096ee4931d73ac08bca0f69806ea844e, prior 111b1df6a68b800c06a5620acf3b232687ade9efc8773926ab3f68d234c09562, independent log 9ccfcf39261dac9db88482d6b46e8ac0d224234069a6eaa7d29c53f44d367624.

Combined source manifest b6d44a3335ae2e2cacee4445698787e3221848204b92113507adba6d8ac12252; 117 native sources and exact original 4.38.0-rc2 pin. Fresh public replay not performed.

## Actual unconditional linear selection and endpoint saving modulus

The native LinearSelection 100 theorem constructs an actual ordinary comparison tree with worst cost at most 100 n for every n and every positive rank at most n. It proves the median-of-five selection recurrence (small n<=120 handled by sorting; strong induction for n>120), discharges the previously explicit linear-selection hypothesis, and gives actual unconditional interval screening. For n=2m and extended nonfull rank 1<=k<n (including all original lower-half ranks k<=m), set j=min(k,n-k+1), let C be the ordinary exact worst legal-path optimum and W the maximum optimum over feasible actual pair-count announcements. Native worst_exact_exists proves these integer optima exist and W<=C. For every positive integer M with 160000*M^2*j<=n, endpoint_worst_modulus proves W<=C and M*(C-W)<=n, with endpoint_modulus_exists proving the same non-vacuously. Consequently for sequences j=o(n), (C-W)/n tends to zero; using the prior native nonfull-rank lower bound W>=n-2 gives (C-W)/C ->0. This real-valued limit is a mathematical consequence of the integer modulus, not a separate Lean limit declaration. Original low-end rank k=o(n) is covered, positive-proportion ranks and the full uniform Conjecture 7.3 remain open. Actual integer controls include rank61 n121, and n640000 k1 M2; these instantiate the recursive theorem without exhaustive giant comparison-tree enumeration.

Actual eleven new accepted sources, 117 prior source/object pairs matched (234 exact), 66 standard-or-subset reports (36 final independent), 9 red attempts, wall 69.092 s. Source SHA 13410666798540ab3f0a8aa0cce6b07a89db9e9c055a86180f65a5d5378846a1, full SHA c4aa436c793fe0e8de77dd58f7689127ea37490fc9abe3e016d80eb164d66642, native receipt SHA 5f0fd57f6fb3c2920fb48e4e18170e2f92f2f55c4b39e63fb43fdb0baaddc45f, source manifest 8dc58168c6ab6c60c6b7a95107565912ff428fd1bdd5b483eac34ede2ce46d42, object manifest c758929a7c5f29a666654f60e1d39529e4509f6769cf48cd906291801a332306, prior bb5bb8a52a842b8c17757f00560418c6b9b5233c0766ae5ae3e8928552b83946, independent log af585717e250831f3c56bfc6b351e50b003875692e3967bd8bf7f392f9dae636.

Combined source manifest 13c6cd7865d1a8f590fca5b7797a8730f62ea6755a0d37baee516da9cba12eb4; 128 native sources and exact original 4.38.0-rc2 pin. Fresh public replay not performed.

Classical prior: Blum, Floyd, Pratt, Rivest and Tarjan, [Time bounds for selection](https://doi.org/10.1016/S0022-0000(73)80033-9), JCSS 7 (1973), 448-461, established linear comparison selection. The native constant-100 median-of-five verification is not a claim of discovering the classical algorithm or improving its known constants. The endpoint application is the specific scoped result.

## Dense-rank announcement computation obstruction (not a selection-gap theorem)

For each positive integer q, n=4q and median target k=2q (the paper original lower-half boundary), an arbitrary binary comparison tree with output the exact original pairCount matching announcement, correct for every injective order, must make at least q comparisons on an explicit input with announcement zero. The same lower bound holds for an arbitrary Boolean-output tree correct for testing whether the exact count is zero. The all-zero-bit order and one-flipped-bit orders have original counts 0 and 1; each query can distinguish at most one bit flip, so the baseline execution needs q distinct sensitive charges. The actual eight-key controls verify the scope. This is a linear lower bound for computing the annotation, or deciding its vanishing, when it is not supplied. It is not a lower bound for the promised rank-selection comparison gap, not a refutation of Conjecture 7.3, and not an obstruction to all possible selection algorithms with the promise. Positive-proportion-rank promised selection remains open.

Actual four new accepted sources, 128 prior source/object pairs matched (256 exact), 20 aggregate nonempty standard/subset axiom reports (13 final independent statements, twelve standard/subset and one axiom-free), 5 red attempts, wall 35.968 s. Source SHA e98c8c493c3d19c5c9949ccd60ea78c09169948acfb842efd1cc90c77ec04aec, full SHA 77255bd465a208bf2015f26d4e6898c64bdc56c34cc022780f6a754285b6a792, native receipt SHA eb9c408dee965288cd0698c336346430b74d4d0b831be8f04370002e00537b6b, source manifest 18cb197eb086ef5ea75caed7615c91cbd74a95c7f38cfaedf5b143fdb99d39cb, object manifest dfd9e360a7d486d819865d367ca68f1c244038d12a57ee76514ce0cea75f71fe, prior 49feceb1c35bc3c178de30b83a58856d7fb18baa992d57a669be77ee4bf02e1f, independent log 6ccb4c88572d3290d769b55e77be599d023718c42748488edbd854a568db4220.

Combined source manifest bef344e0dce4c1ea5a590ea6d3ff9f0bc4e8f03725c35024ecd5d3e35a19c929; 132 native sources and exact original 4.38.0-rc2 pin. Fresh public replay not performed.

## Dense-rank promised comparison lower bound (141-module increment)

For the original matching-count selection model, let n=2m, human target rank k and supplied announcement r, with s nonnegative and 2r+s=k. Every correct binary comparison tree having actual query cost at most C on all legal injective inputs satisfies choose(m,r)*choose(m-r,s)*2^s*2^(k-1) <= 2^C. Legal leaves determine the exact first-k key set; for each such set the actual trimmed tree needs at least 2^(k-1) reachable leaves. Explicit labelled pair/singleton tags encode disjoint legal sets, each realized by an injective order. This is a comparison lower bound under the supplied promise, distinct from the earlier obstruction to computing the promise itself. For m>=3, original median k=m, r=floor((m+1)/4), and d the least natural exponent with m<=2^d, the selected announcement's attained exact optimum is at least 3m-1-d. The native arithmetic proof uses a four-residue induction, not a bounded search. A feasible selected announcement and the attained worst-announcement optimum W are established; W>=3m-1-d and W is no larger than the attained ordinary optimum. At eight keys, human rank four and announcement one, the exact optimum exists and is at least nine; this is not a claim that nine comparisons suffice. Six-key consistency and a forced self-query/pruning control are independently checked. In particular the median lower bound is 1.5n-O(log n), not an exact median cost or a resolution of the positive-proportion-rank asymptotic conjecture.

Actual nine new accepted sources, 132 prior source/object pairs matched (264 exact), 49 aggregate standard axiom reports including 25 final independent import statements, 9 failed diagnostic attempts retained privately, wall 91.972 s. Source-only SHA eacc8f9563c0b58dc5ac7d1c657e69362493d3ae59d6d4a9fa7a3790c6755e82, full verified SHA 36d06413fd834ac97d9b46bb32a61e1545656d89180d362d3c6c10404bfbb610, native receipt SHA 07218fa683e69a9994388167db15a1543d371a18c9f903e51cdae57cdc8e550e, source manifest 88805e93d9a49924a874c338ec6e847cd5f500b48c8809512cc0b270d79bd34b, historical accepted-object manifest d19df2e6526e5d0b420ac5cda8eff7797a199b526dbea155bcbd505b1928b80e, prior source/object manifest efc7efff10b030b4c6f59b5b10e08cffa7b6b18cfec896b3298447f13c1f2aa4, independent log 0a1924fb61d5804fb79d39fb19c67453d6f095762d83ac198c969afaebf0df2a. All 9 accepted source and native object hashes were checked; old 132 public source bytes remain unchanged.

Combined source manifest eb245bc5b2b8a6b57cec90b75783b99b86e6b907154266fe6fba2a15ce84f38a; 141 native sources and exact original Lean 4.38.0-rc2/Mathlib pin. Fresh public replay not performed.

## Weighted median lower bound (155-module increment)

For the original matching-count selection problem, let n=2m, m>=32, human median rank k=m, selected feasible announcement r=floor((m+1)/4), and d the least natural exponent satisfying m<=2^d. The selected announced exact comparison optimum A satisfies A+d>=3m-1+floor(m/96). The attained worst-announcement optimum W satisfies W>=3m-1-d+floor(m/96), and there exist exact ordinary and worst-announcement optima with W<=C (ordinary). The native proof weights feasible top sets by the number of connected components of their comparison graph, uses permutation symmetry and finite double counting for comparisons touching a fresh matching pair, and obtains an explicit legal adversary path with potential gain factor 9/8 relative to binary halving on enough such comparisons. Its arithmetic gain and threshold lemmas are uniform in m, not an enumeration of comparison trees at large n. The m=96 (n=192), rank96, announcement24 exact optimum exists and is at least 281; the value 280 for that exact optimum is explicitly excluded, not a claim that 281 comparisons suffice. This strengthens the previous dense-rank lower bound by a linear term and makes no assertion that the ordinary versus worst-announced relative gap vanishes or stays positive at proportional ranks. General Conjecture 7.3 remains open.

Actual fourteen new accepted sources, 141 prior source/object pairs matched (282 exact), 78 aggregate standard axiom reports including 43 final independent import statements, 17 failed diagnostic attempts retained privately, wall 110.328 s. Source-only SHA 6046b4259c3028445583205209123fcc56d9c82405ececa76445172acc7048bb, full verified SHA 070a96c17029638cfd2deeffb4b58ba8109de906e5fec4dc0ff9eadd018d9a11, native receipt SHA fbe3570a9073f850840147c72f8351d5c38942b1d67cf707e1806139a14e9212, source manifest 5d26d367490800ede00216699b95cfe2ed25c4a32dc009eef3bc03899df34ed4, historical accepted-object manifest b4a2fd82524802daacf2500bf0f228f6017b2eee81961922d4ab3435e2390b56, prior source/object manifest 9bdf673cd1f88c21b0c2d177cee50fe445e2220831cfa71c3a3f541a04a16396, independent log 84af5a16209ce11566faf5329ea8085de8d41dc0095d7ba3046c02ac3ffa5a08. All 14 accepted source and native object hashes were checked; old 141 public source bytes remain unchanged.

Combined source manifest 18864f19ad5ccf0d793a968192489da27efc54b540324229336a918b3c0ae8f1; 155 native sources and exact original Lean 4.38.0-rc2/Mathlib pin. Fresh public replay not performed.

## Legal-set count mode and weighted lower bound for original ranks (162-module increment)

For the original matching-count selection ranks 1<=j<=m on n=2m distinct keys with a fixed matching, the actual number of legal first-j sets with announcement r (0<=2r<=j) is A(m,j,r)=choose(m,r)*choose(m-r,j-2r)*2^(j-2r). The largest maximizer of this count is r*=floor((j+1)(j+2)/(4m+6)); the only other maximizing r is the feasible r*−1, precisely in the divisibility case (j+1)(j+2) divisible by 4m+6. This is a maximizer of top-set count, not a claim of maximizing actual conditional comparison complexity. For m>=32 and 2<=j<=m, define J=floor(min(floor(m/8),j−r*)/12). The native weighted legal-path argument proves A(m,j,r*)*2^(j−1+J)<=2^C for any correct comparison tree at this feasible announcement with worst legal cost C. In particular the same inequality holds with C replaced by the attained worst-announcement optimum W. If d is the least natural exponent satisfying A(m,j,r*)<=2^d, then W>=d+j−1+J; attained ordinary and worst-announcement optima exist with W no larger than ordinary. If m<=4j, J=floor(m/96). The proof uses exact adjacent count ratios, bijective native tag encoding and the bound on touched matching pairs at every correct leaf, then a parameterized actual weighted adversary. Finite count controls include the two tied maxima for m=6,j=4, and mode/bonus at m=96,j=24. The earlier weighted median bound remains in the same artifact; this extension is an exact integer inequality on all original lower-half ranks j>=2, not any claim about asymptotic Stirling bounds, the actual worst announcement maximizing comparison cost, exact optimal general rank depths, or the general relative-gap Conjecture 7.3.

Actual seven newly accepted sources, 155 prior source/object pairs matched (310 exact), 44 accepted nonempty standard-or-subset axiom reports and two axiom-free controls (final independent import has 27 statements: 25 standard-or-subset and two axiom-free), 3 failed diagnostic attempts retained privately, wall 34.404 s. Source-only SHA ebaae732ee0c23bb232c455a4464d287cebf10af867e4da5b3efbee7618beac8, full verified SHA ca4ae40ac54a3a52d0d2d6f5501b59d9cc3e4b4bf75c720af594542af558717c, native receipt SHA 5470217bafd41a5139e53f5bb96b1607b5e5a9824c111f3bebe199d1812c62a6, source manifest b330f8b9ccae6ffa9958029a45ccb088a97707405e1dba926f35a21e94bd388f, historical accepted-object manifest 39a61f625a633ecb8cba3c56628fcc798e169864122f67584c0fe43f3e8368b8, prior source/object manifest 2b81e6cf371dc1d1bae8d7c4ae69ff33ac82fe5aee4e92e21a332d2331df65ba, independent log 2651f3e31f766601e0c513cefe12d44763c777872dab12a7874afa04a84b7613. All 7 accepted source and native object hashes were checked; old 155 public source bytes remain unchanged.

Combined source manifest 872afda581fccc501e4eeaff193a24d4369c436260e13d0d610acc8b7642f136; 162 native sources and exact original Lean 4.38.0-rc2/Mathlib pin. Fresh public replay not performed.

## Restricted complete pair-comparison prefix (167-module increment)

Restricted complete pair-comparison prefix. In the original matching-count selection problem with n=2m distinct keys in fixed unordered pairs, human rank j=k.val+1<=m and announcement r with 2r+s=j, assume a correct announced comparison tree admits a witnessed initial path of m pair-only comparisons, each comparing the two distinct keys of a previously untouched pair, reaching a complete oriented-pair state consistent with an injective order. For any uniform legal-path upper cost C of that tree, the actual native bound is choose(m,r)*choose(m-r,s)*2^(m+j-1-r)<=2^C. The proof uses an exact feasibility equivalence for legal selected sets in a feasible native state; compatible oriented pair categories give an explicit injective subfamily of size choose(m,r)*choose(m-r,s), and merge components of the chosen set give the common potential weight 2^(j-1-r). Native suffix potential halving yields a legal completion, and the witnessed prefix contributes exactly m actual comparisons. Thus at median j=m>=3, r=floor((m+1)/4), for any natural d with m<=2^d, C+d>=3m-1+r. This applies to trees admitting that complete realizable prefix, not arbitrary comparison trees that interleave pair and cross-pair comparisons, and not an unconditional minimax or Conjecture 7.3 result. The prior unrestricted all-rank weighted lower bound remains separate.

Five newly accepted native sources and 162 preceding source/object pairs (324 exact digests). 26 accepted standard axiom reports including 16 final independent statements, 7 historical diagnostic red attempts and one explicitly rejected empty-output exit-0 attempt. Accepted wall 43.184 s, worker CPU 42.672 s. Native source manifest and actual local object digest manifest e17f502923a6f2a2233fc90f6f7e34be2dfee019d2429ab929d79876c85ba175 / 711534e131cd027f9319065382e40964c9ad827d5b15bb2a99cac9adcb9efbf5; prior exact source-object manifest 9f38fe8b4d386556da188d29d2866733449dce24704697703337f7268198952a. Source-only SHA f4ddc6c96b105da8b534904c053d62ab2f150f32f343af12baf4eef0fe550e88; full verified SHA 50c1882837a991d20d7d423dc0554d89dda97cb4ff1b3eb995d7cb3a43845ac2; native receipt f6c7ffc113706b401fdd9f872a470bf4413c09a3246461ced487e98cc2d6cf04; actual independent log 84679791657058ac54a6137e2016faae1f4ff362e72256d4015fa4feacbc58e7. Combined manifest a48c7618c76c4dd8a8006921f84279e7dca7cd8c34ee2fdb660131fb42790a9c, 167 pinned native sources. No fresh public replay or external checker claimed.
