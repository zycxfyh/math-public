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
