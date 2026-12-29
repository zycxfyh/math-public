# Native verification

- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Minimum seven, 33 proof modules; independent final import four
  axiom reports. Two historical standalone tool smoke files are
  not needed for the proof closure.
- Three-root basis, 13 modules and 10 independent native axiom reports.
- Four-root initial existence/exclusion, five modules and seven
  independent native axiom reports; the subsequent exclusion through
  eight uses eleven modules and six independent axiom reports.
- All audit reports use the three usual kernel axioms or a subset.
- Source manifest SHA-256: `9c986f68094fb3a3e8f7e5c15f52254fb6b4524ed64692cdc6c2e4921436095c`.

## Minimum-seven

Verified full archive: `963b93e789713896d08b62b08c134c2351bb8e84528db5186f42ac774135d40e`. Native independent audit SHA-256: `6b726fc874f9595d4faab31c123e06ae13f9b4f66eb36373c65538c4e4429d04`.

```text
'LovaszMin.nativePerfect_iff_subgraphMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.matching_smaller_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.matching_seven_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.lovasz_minimum_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Three-root basis

Verified full archive: `4094806db19603772b79cccb4ae7dc45fff2e711f4f6b2aa74b1e8dd10522463`. Native independent audit SHA-256: `5b92689b6de317c983462e4bda8d232f45fc946cdcff1eba7b69dbe9eb7e8c16`.

```text
'LovaszMin.BasisCatalog.original_basis_full_catalog' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.original_basis_iff_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.GenStep.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.generated_not_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.signature_order_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.represented_vertex_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.original_basis_order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.empty_three_roots_not_basis' depends on axioms: [propext, Quot.sound]
'LovaszMin.BasisCatalog.empty_three_roots_no_catalog' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.BasisCatalog.distinct_families_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Four-test existence at thirteen and through six

Verified full archive: `c287e09d7f5d3009a9747660e7c0d1c05458c793b994c565d7f345e98de7b126`. Native independent audit SHA-256: `4659d020856732c17245b84817e5edfed00a17f5b4b8a3e464b50fc396110b1d`.

```text
'LovaszMin.FourQualification.original_t4_exists_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourQualification.original_t4_excludes_through_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSmall.control_first_bad' depends on axioms: [propext, Quot.sound]
'LovaszMin.FourSmall.control_other_factors_good' depends on axioms: [propext, Quot.sound]
'LovaszMin.FourSmall.control_repeated_admissible' depends on axioms: [propext, Quot.sound]
'LovaszMin.FourSmall.control_repeated_not_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSmall.control_empty_test_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Four-test through eight

Verified full archive: `793a108a808be97ebb12fcd4cee20d3ad778545d04671a35f48d0e0510cef094`. Native independent audit SHA-256: `f2f046a9c6ef88b0499b53e0baf4620cb522fc9ee992a8918b2ee139c7251719`.

```text
'LovaszMin.FourSevenQualification.original_t4_excludes_through_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSevenQualification.original_t4_excludes_through_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourQualification.original_t4_exists_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSevenPaths.control_wrong_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSevenPaths.control_unforced_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LovaszMin.FourSevenPaths.control_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Selected independent checker closure (three-root basis only)

The exact native 4.35.0 export of eight selected original basis
declarations and controls had 39199115 bytes, SHA-256
`bc96d591de21ffc4c1824587b5634866ade13e609bcf529364f64f069b58e593`.

Nanoda checked 8320 declarations in 5.037 s, exit 0. Con-ron checked
7593 declarations in 5.237 s, exit 0. A forbidden-choice export
and an incorrect selected theorem type were rejected (exit 1 each).
The selected declarations are:

- `LovaszMin.BasisCatalog.original_basis_full_catalog`
- `LovaszMin.BasisCatalog.original_basis_iff_unique_signature`
- `LovaszMin.BasisCatalog.original_basis_iff_local`
- `LovaszMin.BasisCatalog.original_basis_order_bound`
- `LovaszMin.BasisCatalog.signature_order_counts`
- `LovaszMin.BasisCatalog.empty_three_roots_not_basis`
- `LovaszMin.BasisCatalog.empty_three_roots_no_catalog`
- `LovaszMin.BasisCatalog.distinct_families_negative`

The native receipt binds the original module sources and object digests.
Independent checker coverage applies only to the stated selected
basis closure, not the minimum-seven or four-test results. Fresh
public-checkout replay is pending.

## Four-test exclusion through ten by native finite union certificates

- Exact full native proof closure 701 source/object pairs; 98 previously qualified prerequisite modules and 603 new proof closure modules. The 62 historical public modules are unchanged; 58 of them are shared with this closure, so 643 source paths are newly public (603 new proofs plus 40 earlier qualified prerequisites). The combined project has 705 unique Lean modules.
- Native 382/382 certificate blocks, 102 row-data modules and 102 row proofs, three profile assemblies, 67,390 explicit checked reasons and the original finite graph bridge. Terminal independent native import exit 0, 2.435 s. Two actual negative controls are checked. Previous SAT experiment remained UNKNOWN; no external proof oracle, new SAT call, native_decide or second kernel was used.
- Actual successful shard compilation 4250.659 s; peak shard RSS 3905864 KiB; separate semantic qualification 102.172 s. Actual 521 axiom reports (rechecks included), all standard axioms or subsets.
- Source-only qualified archive SHA-256 `6a8c8f31d5a29ca972af79fbe706079988b1d3b4c3fc71bb3638faf9aab29986`; manifest SHA-256 `5fff27e8a03a9f03e2a238fa58ca33d6d1c078388ac622d335412b9889563cf4`.
- Full verification archive SHA-256 `173b32a3aae7e484f25cda9901f0ff66e3b0a535cd58d9584dff66e02752cfb9`; qualification receipt SHA-256 `eb170d009a2d859ad48a1049e0d6ec0f4dc40e996571074db863920f85d4e595`.
- Final compiled source SHA-256 `0f0390c74f4082a249699b971f36c748a446043f70920f816e56f9d41dd1d71d`; compiled object SHA-256 `10a43fd534d15313f5b14188d581bc0fdf6f9dac8f1c3cae3e0398a47ec56d82`; terminal import log SHA-256 `8461c59c94c51d00cc4480b4fe11931eaa7a41fd0149081fd9a26c89c620ecaf`.
- Actual semantic receipt SHA-256 `efb8872b69ab833fe4874247ae4e1986d47106a66a0bbaa5d87d00fd47909cee`; shard ledger SHA-256 `0edd232fb87218580a113d8643b7b4d0358a6ac94762373d6d04f9a373a74c9f`; source plan SHA-256 `eeec8f3bf44ef0692667032bc4312d7696db3c04c21d453cf28eab13c2fc4e70`.
- Private native artifact resume qualification receipt SHA-256 `d8a8989f7c6dda901e8294a7fcf072b6ef53bc3f86ec0c184eb3df283e89d1b0` (1402 source/object files; restore and no-compiler reuse verified; not a fresh replay).
- Combined 705-module public source manifest SHA-256 `dbc4f72520b180ebfa3b030696533f4f0a6fc99d973c36f6327103dd624dbe19`.

Terminal actual original matching signature and axiom checks (Lean 4.35.0 prints `choice` for the standard classical axiom):

```text
LovaszMin.FourNineUnionNativeAudit.original_t4_excludes_through_ten_by_union.{u_1} {V : Type u_1} [Fintype V]
  (G : SimpleGraph V) (Z : Fin 4 → Finset V) (hn : Fintype.card V ≤ 10) (hZ : ∀ (i : Fin 4), (Z i).card ≤ 1)
  (ha : ∀ (i : Fin 4), ∃ M, M.verts = (↑(Z i))ᶜ ∧ M.IsMatching)
  (hm : ∀ (a b : V), G.Adj a b → ∃ i, ¬∃ M, M.verts = (↑(Z i))ᶜ ∧ M.IsMatching) : {v | 3 ≤ G.degree v}.card ≤ 4
LovaszMin.FourQualification.original_t4_exists_thirteen :
  ∃ G Z,
    (∀ (i : Fin 4), (Z i).card ≤ 1) ∧
      (∀ (i : Fin 4), ∃ M, M.verts = (↑(Z i))ᶜ ∧ M.IsMatching) ∧
        (∀ (a b : Fin 13), G.Adj a b → ∃ i, ¬∃ M, M.verts = (↑(Z i))ᶜ ∧ M.IsMatching) ∧
          ¬NativeBipartite G ∧ 4 < {v | 3 ≤ G.degree v}.card
'LovaszMin.FourNineUnionNativeAudit.original_t4_excludes_through_ten_by_union' depends on axioms: [propext,
 choice,
 Quot.sound]
'LovaszMin.FourQualification.original_t4_exists_thirteen' depends on axioms: [propext, choice, Quot.sound]
'LovaszMin.FourNineUnionNativeAudit.reject_identical_alternative' depends on axioms: [propext]
'LovaszMin.FourNineUnionNativeAudit.reject_loop_fourth_witness' depends on axioms: [propext]
```

The new statement is stronger than the nonbipartite restriction: every finite simple graph of order at most ten, any four deletion sets of size at most one (including repetition and emptiness), native complement perfect matchings and edge-minimality satisfy at most four degree-at-least-three vertices. The retained earlier thirteen-vertex nonbipartite witness violates that count. At even order each deletion set must be empty by matching parity, so edge-minimality leaves only a matching; with the exclusion through ten, the possible minimum counterexample orders are 11 or 13. The order-eleven case and classification of larger counterexamples remain unresolved. The formerly conjectured unrestricted bound is already known false. Fresh public-checkout replay has not been performed.

## Four-test exact minimum thirteen, sharp small orders, and distinct witnesses

31 strong hierarchy modules first established high-degree maxima upper bounds at orders 5,7,9. The 132-module increment verifies a native finite proof with three profiles, six tables, 6741 rows, 250 alternate requirements, 124 residual graph pairs, 153 root-pair certificates and 612 maps. It excludes every order through 12 for arbitrary finite simple graphs meeting the four original deletion and edge-minimality requirements, including repeated/empty tests and without connectedness or nonbipartiteness premises. The previously verified nonbipartite order-13 witness gives the exact minimum counterexample order 13. The three-module final increment gives at least three mutually nonisomorphic minimal witnesses, and exact greatest degree-at-least-three counts at orders 5,7,9,11 equal to 1,2,3,4 respectively, including nonbipartite witnesses. Order 13 has a five-high witness; no matching upper bound or complete classification is asserted.

- Terminal minimum source SHA-256 `a9493f124eaa0f28e0b4622f872b047edb2cb11e9b736632dee3627c1424f0bd`, object `737e00c9d47fd3319ba15159563404c53092dac4944809b19ba910d7e94fb637`, independent source `2030348cd870f1fa531874ecb37889ed2757d03e139cb2e2fd5b814ae3d3a60d`, import log `e0c5641d0d18e9b7af604082541b8fb19ce7635f2bd3e245993560debb93b0bd`.
- The original through-ten full build archive `4cf0ebd6ea8848e2bee03605d158c58f1029f9c09786febc568b2e853bd791cf` and the retained native resume archive `173b32a3aae7e484f25cda9901f0ff66e3b0a535cd58d9584dff66e02752cfb9` are different containers; each of the 701 old sources and corresponding local object digests was verified, not recompiled.
- The earlier historical hierarchy record stated order 11 unresolved; this is superseded by the actual minimum-thirteen proof. Original SAT UNKNOWN history is not used. No claim of fresh public replay or independent second kernel for these increments.

Qualified increment archives and actual receipt hashes (SHA-256):

- strong-five-seven-nine: 31 new source/object pairs, 125 accepted axiom reports, 172.713 s successful native compilation, peak 3356360 KiB; full `4efe44686768d0351ab99d31135f205291ad5b6b434454fb4a27731ef5ed89f1`; receipt `16384e06cd8663cb851581f489bc43e771ac1ba346c13fdd7ba14a70992155c3`.
- minimum-thirteen: 132 new source/object pairs, 24 accepted axiom reports, 579.914 s successful native compilation, peak 3761940 KiB; full `b766ca3dfc8e4221ec35b81bbe7be21075b8038db632cbb983b86af3ecd4a107`; source `af2af52357895cf64b75860411313eff02bcfc0f90c21b1178ef8f997e3f5ed5`; receipt `107644851d3f144371f1a7f06f92d3d77d028a68da0e3941f10ef3519873aa80`.
- distinct-sharp: 3 new source/object pairs, 21 accepted axiom reports, 13.996 s successful native compilation, peak 2853944 KiB; full `37841c53a06234621f43e70eff621d009a12def2727dee13a7dad1655bb11d78`; source `7234ad82b756173fee8d1dbd1c6f0d8389071ead02aa1f158a439a1a5cc06b54`; receipt `a573c7e71b1846bd0836424a1aab08688c286fcf03a26f97c7603129b73de150`.
- Combined 871-module public source manifest `c3665ae9ac6a19316c38896154cd237294bf5e37b395e48ab5072d01438ac4b2`; all old source bytes preserved.

## Bipartite r=1 original structure, exact high counts and Greg bases

10-module compressed-tree proof uses native matching and minimal edge deletion, all roots in one bipartition side, reachability via complement injection, native tree parent choice, original graph equality and marked leaves. Seven modules give the sharp maximum for all orders including even n=0 and repeated/empty tests and the distinct-root lower witness. Thirteen modules prove the complete original three-generator basis characterization by a once-subdivided Greg tree, sharp greatest order and degree equality. Native fixed marks exactly the image of tests; no unverified count enumeration. Full biconditional and forward preservation of actual generator relation are proved, not a restricted edge-minimal-only substitute. The tree class and its enumeration are classical Flight/Randazzo; see preprint notes for prior attribution.

- Core actual independent audit `33439e603b2513a32036559aa03d3d62ae186acac0bdb4abbeb6c245032d7195`, sharp `4d8d57b6233aa239e85e6299cb37cfabf5079745d1c882b92332a3a3bdb09cee`, Greg basis `ff4c1ef8a2d85de61049415e3ee1345f95e8241f4602ea4e5e46ac6a26465e0e`. All standard axioms or subsets. Native replay remains pinned 4.35.0; fresh public replay has not been run.

Qualified increment archives and actual receipt hashes (SHA-256):

- bipartite-core: 10 new source/object pairs, 14 accepted axiom reports, 22.157 s successful native compilation, peak 2508392 KiB; full `5130c7c6930c9f79c08a4973706202429536782494b54e3245a5785733f0809e`; source `2a80be02675ab2fd1fe98111d1d4b5c94019f1b0a8945270f1a3b09b28ee0821`; receipt `84572c7aeaa8e7cae4a4f7a21c1d658bbb18da1e452599090e9280a3bcc59d40`.
- bipartite-high-sharp: 7 new source/object pairs, 13 accepted axiom reports, 19.300 s successful native compilation, peak 2519756 KiB; full `dbffbbfa203efd87b6a38b0266e394bfadc50720156d391b014e899a597e024a`; source `102e659e93111505421e11c348ff20aa2506c05dc1ea234f98b6cbb401d7533b`; receipt `2b0a8a6f9121c6b5239755dc861c493f1b244a50b0459c317098acc80694ebde`.
- bipartite-greg-basis: 13 new source/object pairs, 45 accepted axiom reports, 31.853 s successful native compilation, peak 2539820 KiB; full `a437776bc10a58a5864a015d28d4c48fa6dfd324e9fc7f3ab58460de6cbb933c`; source `013587725b79f8725a29147725d109033c71065ca48f49334400ec5fbc7c7768`; receipt `1d5fa04dbbe0f497343ab6c9373f4f99ffdaeae749cdac0bde1740f178d1c7da`.
- Combined 901-module public source manifest `06fcee00dce1bb9cf46227f10f568a709c87766670e557d64a31758d2852c281`; all old source bytes preserved.

## Restricted four-arm exact classification

Restricted original finite native 13-vertex graphs with four distinct marked singleton roots, each a leaf with degree-two neighbor. Original Mathlib admissibility and edge-minimality with >4 high vertices imply a unique root-fixed canonical pairing. Pairing cardinality 3, all three realized with five high vertices and nonbipartite, and a single class up to root permutation. This is not the classification of all 13-vertex minimum counterexamples. Three distinct-pair forbidden iso controls, three nonbipartite and one pairing count controls. 18 standard independent audit reports.

All modules were actually kernel checked at the exact pin above. Historical comments saying candidate/uncompiled describe their initial state only.

Actual six new accepted sources, 756 inherited object/source bindings, no old module rebuilt. 18 standard/subset reports, successful 16.455 s. Source SHA 02c5201166280fc65bdc47d747ba9d15af929b0be4ae708e57c2da73c45d093f; full SHA ebfd5c755599295392eaaf3271bf9c18bdd828516521369ea6420ce1640778d1; original receipt SHA 1daa5b945f73ff9ffbce737054ec82c0c1da91798042c1cf2a853185b44acc89; independent audit SHA 0d0334d11a2f2dce76dc276cb7efc59990a7c6918319b5ac0c87c2f2b126d91f; source manifest be1730733121187253e4503cff7c56d54e1be06ff6b0936a8652f22813cfad0f; full manifest 2fdf365d2fe6493b2aba042951aff63120883934e2c2fbe5deb0ce6dfe54597d.

## Partial development: reduced-single-chord

Graph-independent exact reduced-mate structural lemma on Fin (2*m+1). Given mate involution excluding deletion vertex, path-step-or-same-parity and actual opposite-parity chord noninterlacing, explicit path-only or a single actual even-even spanning chord replacement exists. Not yet the arbitrary graph extraction, offpath common-pair paths, disjoint lifting or bound on actual extra edges. Three positive and one forbidden interlacing control. 17 standard axiom reports incl arithmetic and independent audit.

All modules were actually kernel checked at the exact pin above. Historical comments saying candidate/uncompiled describe their initial state only.

Actual six new accepted sources, 0 inherited object/source bindings, no old module rebuilt. 17 standard/subset reports, successful 12.898 s. Source SHA cc80ab6581f0b8df387ab70a4047d79097fb2d31f54f248f74d6bf6ee515e8ae; full SHA b83d64cb501387e247ee3c263992e7a61efd955adc3bc48a1f5e92a48097a0d1; original receipt SHA fce565cd149e354586d824be007e6e186439227fae6010db4ece12394e32d2ec; independent audit SHA 11a6df49c8839b07a0c16f9f68fbd33be78539da1e87931ff22f0afa01245159; source manifest 46564ae00791a0cda4b853de419fe1e5494a4daecd66d352185039454ae9ab92; full manifest 156c8a5c6f59c6c49f8608d652dd693753884469cee56d658ca768265aa9f175.

## Partial development: shared-boundary-compression-lift

Actual generic native graph bridge. Unique near-perfect matching pair yields even alternating path and shared complement involution; component endpoint pairing and compression of any third original root matching; lift of any compatible replacement using actual component-closed selected union, common complement restored. Parity/noninterlacing of compressed mates and edge-count theorem remain open obligations; no final dense bound or n13 global high bound claim.

Actual six new accepted sources, 734 inherited object/source bindings, no old module rebuilt. 23 standard/subset reports, successful 14.138 s. Source SHA 433c83402042727da1e931f2e497e20053488672eff1dc37f4d3193861dda08a; full SHA ee4706de818c634f9a9ea48fdc9c0b4073f9d098699c8ad0bfc9bb35d1ce91a6; original receipt SHA b82a9143dea326b9bbd86ca825dbbf39c7a2da27f0e1002adaa543036bcd6d2d; independent audit SHA 7a6453d673afc4cbd0da056e0a27680f6ab2d51524bbd487e75f35a1c09655be; source manifest 3a46a93f7d2d4979d403c2c720cef442cb4c2a00edf4cb26fb283f07848db2c8; full manifest 5d6d06ea188c449f75980fefc85dd6a46dd5d30948d5a4b171d1ad5f86479160.

The 919-source combined manifest SHA ea309d34420e039c5bff8a569624a7f1487ad278f7527b5241de41fce987d063 preserves the old 901 exact sources. The final restricted classification is distinct from the 12 additional partial development modules. No full dense bound, general h13 classification or public fresh replay is asserted.

## Universal two-unique-root edge bound and exact dense thirteen reduction

For a finite simple graph on n vertices with a finite distinct singleton test root set X, admissible and edge-minimal for this root family, suppose two distinct actual deletion matchings are unique, and share c unordered edges. The native decoded graph satisfies E <= n-1-c+(|X|-2)(c+1). The compression parity/noninterlacing, efficient actual component selection and lifting, and charging/counting passage are now verified for this universal theorem; the earlier partial modules below are retained as historical dependency stages. In the original Mathlib matching semantics on arbitrary 13-vertex finite graphs with four deletion tests of size at most one, allowing repeats and emptiness initially, and with original edge-minimality, at least six vertices of degree at least three imply an exact normalized case: four distinct singleton roots, every one of nine nonroots high, all degrees between two and four, exactly 18 edges, exactly one unique test, and (high,degree-four)=(9,1) or (10,0). This is a complete native reduction, not an exclusion of the residual U=1 cases, not the full maximum high count, and not the complete order-13 isomorphism classification. A C7 actual matching and edge-minimality control with unique endpoint tests and a mandatory-chord removal negative are verified; no new large graph enumeration.

Actual fifteen new source/object pairs, 872 inherited exact source/object bindings, no old rebuild, 49 standard-three axiom reports, successful 43.424 s. Source 28fd31fa6fb6b77fbf213ea9f4111da9b17057f9e3753332eac9fbfdf1446570; full 55bcb7643d3988c3e39a6a947d9b182f790134db8302481fa7c3d4fc34c111ad; receipt 15932877b750150631bea80b7953ad4f18b1266a7035ce0c9a1ec2d13695ee48; independent audit 4a82afe86e16ff73bad894f54de3d4d26fdacb80d3e1406fd844aaac361cc142; source manifest 4693133bb4d860b4281fd88760caa6da4effdabfb23d9d561282b03ef85c6415; full manifest dc5ed0c87332fd31acbf832b909a0e792a81a530791a5a5099da6d6455e7e796. Combined source manifest 9cd3bb9401f5ca4f1096008d2057ca004f9b7500e8355467c13548b29fbeea1d; 934 native sources with all prior919 bytes retained. No fresh public checkout replay or second external kernel.

## Exact maximum five high-degree vertices at order thirteen

For an arbitrary finite simple graph on 13 vertices, use four indexed vertex-deletion tests, each of cardinality at most one, allowing empty and repeated deletion sets initially. Each test requires a Mathlib subgraph perfect matching whose vertex set is exactly the complement of that test. Assume that removing any actual edge destroys at least one of the same tests (the native edge-removal graph, not merely removal from one chosen matching). Then the number of vertices of degree at least three is at most five. Equality is attained by an explicitly verified non-bipartite witness. Combined with the prior minimum-order thirteen theorem, this establishes both minimum counterexample order 13 and exact maximum high-degree count five at that order. There is no connectedness, bipartiteness, distinct-root or non-bipartite premise in the upper theorem, no classification of all minimal-order graphs, and no order-independent upper bound.

The previously qualified two-unique-root/dense reduction yields four distinct singleton roots, 18 edges and exactly one unique deletion test if there are at least six high-degree vertices. The new native proof derives forced-color saturation, three disjoint alternating 4-cycles, canonical dihedral color patterns, and a normalized stub-pairing domain covering every residual original graph. It checks 21,824 explicit matching words in 208 actual Lean kernel leaf slices, 25 branch aggregators and all_rows over the 135 possible pattern/central choices (110 empty root domains, 25 nonempty root domains, and 19 choices with actual rows). The words either give another matching for the unique root-zero test (20,576) or a matching avoiding a purported forced edge (1,248). The already verified word semantics and native normalization lift each checked word to an actual contradiction; no external matching search is needed during proof replay. The final fresh independent import includes both terminal statements and true positive/negative word controls. The prior dense-reduction and partial-development statements are historical scope snapshots, now superseded for this order-13 terminal question, not retroactively rewritten as standalone complete proofs.

Native pin Lean 4.35.0/eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Four previously verified word-semantics prerequisite modules (15 accepted standard axiom reports, 2 positive and 3 negative controls) are now included once; their previous qualification source 3694140ceb5b2311a2af3585e1014a2c38e0f44b1d38fae3b3bbf613add9eac7, full 1bf527e2a83a2b74c1d0fa58270809dce6c6197062554b4fb431e79844619659, receipt 03a4608176e5cb825f919a3381ffc9b2c5bd4803ae8a63bf263693042d08a4e2, audit cba0956f3c0b254af3a49ae98a4afd58570ec61be17405304bb7779ff2660dec, source manifest a0c50a24ea5fd32c4b19f119a8eb4088abfeff323f2420845cbf376ca450b31b, full manifest 4e8d95a1c2240b1a7161932543f6dd86809c212b2651e888983b527956e2c581. In addition, 248 actual newly qualified modules: 11 core, 208 leaf slices, 28 aggregates (including terminal and audit), and one final fresh independent import; all 90 ordinary-axiom reports, including 12 final independent statements, 2 positive and 5 negative controls. There were 30 lost-object reconstructions caused by cloud snapshot rollback, not additional proof results. Actual retained leaf receipts 1829.433 s, core successful 33.002 s, aggregates 54.483 s, fresh import 2.138 s. All 893 inherited dependency bindings checked (889 already public exact-source bytes, four new-to-public qualified prerequisites). No old public source changes.

- New source-only archive f4ce3b8fb8e03fd73155460e38430eb3fa89523f449f960fa561dbc630f8014c, full verified archive fe2f77f3482f9e68b6dadeaedc275c4cf46f633990b9e71b31a121ddbf61aa45, receipt 19574a6ad5d77d0c6b3c8c90159c24ad2aa0f250873249e501f1752a30930629, fresh independent audit 71668aa4350b6d5650eafed7a73576eb75b70e39c97faa8b49e8df663e78fbd0; source manifest 3e22d03bd4f06c25cfc7a0bf97461e0e46a242e79a16004c52f519077e3895d2, full manifest b36568f9f0aee80409fa51b4453b43cf63cf14f472536e12f694a904114995fd.
- Domain ordering digest d1c633d5374eee74e38777383e8b2d2498ee2875007208beebb234a57ea22669; explicit word data digest dde9100c18a9a1f8ecec91325456ef6e7276a9d90b8f8491055aeb8f67c9605f; exact final order 27b1ac1fdfdc4b07906af829e1488122d78a7f817b46c30eabee5681ab99b55b.
- Native terminal source 909cb14ce951a29085eadc1a0bf0e6967cf003e7d774b4b22105fdb1bee22d94; accepted object 22c0f3a4a903976ca29da43d336c2f94a770d7f65a82e930ff8a849bba7af644; fresh independent import source 0e3e114f06f488fc994e93e2990adb956825202bbbc70725f06584c8af1b1957; accepted object 9162bbb42a502c6821d53b74509c5381f5ef0f5b797a31839b97ba5ee58a7fff.
- Combined exact 1186-source public manifest 91c94c9f3e8fe4bc287c964cbc0a91b2d556924cdf78bbe3df1e4ff53b4d53a3; 252 added public paths (248 terminal proof increment, four earlier verified prerequisites), no duplicates. No fresh public checkout replay or second external kernel claimed.

## Exact three classes of minimum-order four-deletion counterexamples

For any finite type V of cardinality 13, a native SimpleGraph G on V with four indexed deletion sets Z_i of cardinality at most one (empty/repeated allowed initially), require a genuine Mathlib subgraph matching on each complement and that removing any actual edge destroys at least one of those same tests. If more than four vertices have degree at least three, then G is isomorphic to exactly one of the three previously independently verified concrete counterexamples. The isomorphism carries the four deletion sets to the witness's four singleton roots under a permutation of their indices. The native terminal also proves that the three actual witnesses are pairwise nonisomorphic and their minimum counterexample order is exactly 13. The upper classification has no nonbipartite or connectedness premise. This is an exact count of three plain graph isomorphism classes at the original minimum order, also with root sets preserved up to permutation; it does not count fixed-index rooted isomorphism classes or classify higher orders.

The new structural proof uses the already verified native high-vertex caps at orders 5,7,9,11,13. At sharp equality, a low-degree unmarked vertex cannot be isolated or in an isolated K2 component, and admits a clean degree-two contraction removing two vertices while lowering the high count by exactly one. Loss-one cases are a degree-three and marked-leaf pair, or two unmarked degree-three vertices; an exact resource count of marked degree-two vertices or degree-four vertices gains one. Four contractions force a rich five-vertex seed, with unique degree-four center and four degree-two outers; handshake parity and the forced matching edges identify a bowtie. In reverse, the typed slots cover every vertex, edge, root and degree and each step is an arm extension or center split. At thirteen vertices the count allows exactly four arms, or three with a split center whose side sets have size 2+2. Relabeling the four roots and optionally interchanging split centers reduces to three canonical configurations. The three earlier pairwise nonisomorphic actual witnesses map injectively to the three configurations, hence cover them all. The terminal constructs the isomorphism and unique class, including via the original Mathlib graph semantics. Five negative controls exclude interchange of each witness pair, repeated sharp roots, and a split with four arms; one positive family covers all three native witnesses. Only bounded Boolean identities were decided; no new graph census, SAT, external matching search or priority claim.

Native pin Lean 4.35.0/eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. All 19 new native modules, 83 ordinary standard-or-subset reports (including one axiom-free statement) including 17 independent final statements, actual elapsed 64.348 s and peak 2654072 KiB. Actual 1136 inherited source/object digests; all inherited source hashes match existing public manifest, and previous1186 source files unchanged.

- Source-only archive 91898f045fc5c56bd0c91d4c92643b4daa793c69dfa3c880fd66648a1219d4b4, full qualification archive 86b1226159ced0d2b2084950c3e634b621f2d43cf4dac526b19dfe29702cd9ae, exact receipt 6588a59d92e230dcdb119a29a96ce7c4a8e5d6689ef12dc5395eb9c608eee2fd, independent audit b800a057157070be7c1e5200942eef97794fe014af58fc8c7f5af85cf3b0932b. Source/full archive manifests bcd19ffa6b9118b3d6ec7b0defd479f7165e2f1a26698afc1a76c083ae7eda44 / 2c3af296c78f281358c012ca28be0995d8e1dbad73989eec798bc65639924a39; inherited manifest e960cc5949c185d80b0ac7c0a6020840958595ef1ac1cf8626b3534e69df89f1.
- Actual terminal source e77826bd1bf5aa49bc0097128b641fa777df2d809290b4339a7f87ef7b556445, object 2dad11eae592c8b855636d5f1468c2789aaebf194204e0bfe3b2caee533306f9; fresh independent source 0333dc0b4d2446c8cdd5fa48873de3741ee33965ca280f85e5d2f769e15de0b3, object 18ea9b6053940e278d2d2dbd828fe20351f1f6b988b4acdda8c38dfbbf4e6f3b.
- Combined exact 1205-source manifest 3779cf5f73dfdbfd615247d7609a5ff63e025e7f8a2a83dac3a17cef253d18d4. Terminal LovaszMin.ExactFiveGrowth.native_original_exact_three and three_classes_of_minimum_counterexamples. The earlier statement 'at least three' is now an exact classification; earlier proof summaries retain historical scope. Fresh public checkout replay and external checker not claimed.

## Exact 39 ordered-root minimum counterexample classes

The minimum-order counterexamples for the original four cardinality-at-most-one deletion tests have exactly three plain graph isomorphism types as previously proved, and now exactly 39 isomorphism types when the four tests retain their indices. The actual native quotient NativeOrdered consists of SimpleGraph (Fin 13), four ordered deletion sets of cardinality at most one (initially allowing repeated and empty), exact complement Subgraph.IsMatching for each test, actual edge-removal minimality, non-bipartiteness, and more than four high-degree vertices. NativeIso requires an actual graph isomorphism carrying every i-th test to the i-th test, with no permutation of indices. The native_ordered_cover theorem separately starts with arbitrary finite V of cardinality 13, without requiring a nonbipartite premise, and covers every original tight witness by one of the three nonbipartite representatives with reindexing. Thus the exact quotient classification retains the actual original semantics. This is not a count of vertex-labeled graphs, ordered histories, higher-order counterexamples, or any arbitrary-r/t theorem. The native minimum order remains 13.

For the three canonical graph types, actual automorphisms preserving the set of four roots induce permutations of the root data. Root degrees recover whether an arm is extended; following the unique leaf and midpoint adjacency recovers the marked outer, so automorphisms preserve the two outer-matching pairs. In the split cases, the common exterior neighbor recovers same-side equivalence, and the unique unextended root fixes the side. Conversely the exact slot equivalence constructs every permitted graph automorphism with the specified root images. The native induced subgroups of S4 therefore have cardinalities 8 (bowtie, the two-pair symmetry), 2 (aligned split), and 1 (crossed split). Mathlib coset quotients and Lagrange give class counts 24/8=3, 24/2=12, 24/1=24, hence 39. A native equivalence of the sigma of coset quotients with the actual graph-isomorphism-and-indexed-deletion-set quotient proves both coverage and uniqueness, not merely a discrete finite enumeration. Two positive swaps, three negative swaps and the crossed type's trivial root-action iff are independently checked. No graph-permutation census, new solver, or priority claim.

Native pin Lean 4.35.0/eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Six newly accepted sources, all 1154 inherited dependency source/object digests bound; inherited source hashes match the previous public manifest, all old1205 bytes unchanged. 37 standard-or-subset reports including 13 final independent statements. Actual elapsed 16.074 s, peak 2645172 KiB. Source-only archive a3461710cb712d3f31154ed821d3b486e58c6ab3a4c2a62b7fe48f65e5830c4f, full qualification archive e389767aa54bbfbeea07f1ed69ec69b9baf50e9adc42090dcabc3f12ff2711c4, exact receipt c20f1d290ac20fbff160542588fcc22b5f2af8f630e950cd4b47e5d3e33a7c2d, independent audit log fe092a804abd2d4e8fd1795035c875ca9eb94cc433a56c6a144276105e97ee8a; source/full manifests 2c2bbbf54c384602cf5508c882613a096923501eb5e6dbdaed0d95c3b2f37caf / 0a7af78bc2c26906e16e232fd41a31e7fce93fb9c896e777d12c90d35c244bc6; inherited manifest 4bb60424555d13b0e7f5c04d86f78e8478384d11e4801522f54f43d1ca93d122. Exact terminal source 3fc91fa7455b3f7db6a32af27fb3fdf6a87834035f7e7ce8aaa7f60a90410771, object 889a6fdc2a5d1959753c1c928f2301f73942eaf368d58bdf869e483ca3cc3e4e, independent source 19218659b3a00242a2506446db07caf1397f931a479ed7ab8b32f156bee7ea08 / object c014773be1149fcd085f6078a6f54926447b08a9cf5f5801194b0e46ef6e6f05. Combined 1211-source manifest fabd1d6b5a651fbe1c53b603dd4013a7a51d9355b4df2b6660ff4c9327236f20. Terminal LovaszMin.OrderedRoot.exact_ordered_minimum_classes. No fresh public checkout replay or external solver.
