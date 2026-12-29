# Native verification

- Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b).
- Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
- Base: 11 modules including independent AuditP033, 29 audited declarations.
- Extension: 4 further modules including independent AuditRank, 11 audited declarations (5.1609119 s).
- Source manifest SHA-256: `f9147d412350269268823398f5c0f23b9be4cf43bf57619a2b19abcc70378e60`.
- Base source archive: `dfcc7958cfa817e637f109060e3e61dad9639b2dbfaed666c92383cf45db5df6`; full archive: `bb586b2cd1daa38dac14aae2ae6c5f2b178fa24a2236eab628d12b129c092824`.
- Extension source archive: `cd41aed337a61260df57463f1a16b72eb679a5ac846a98317798b1afacf52ca6`; full archive: `df573b51f5bbdfe6b939778d89c73a4343eefe6d74ad717e5d2ec2834bccd4ae`.
- Terminal source OriginalTrainAnswer.lean: `640f75a33766134ce4eb7e6f35caf8ff83ac71d340880433fc53971e5678e25e`.
- Scope controls: quadratic self-dependency yields unbounded degree; the signed shear has bounded degree despite cancellation, outside the nonnegative criterion.

## AuditP033

Recorded native audit SHA-256: `4bbdd1e797c358b56bfca87c99ae5fd3ca96134da07cb899dff0b5be4c3175ac`.

```text
'PositiveQuadratic.Support.bounded_iff_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.Support.bounded_degree_sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.Support.bounded_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.totalDegree_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.coordinates_subst' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_bounded_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.rational_bounded_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.baricMul_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.weight_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.weight_one_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.square_weight_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_eq_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_relation_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_identity_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_identity_of_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_degree_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_bound_and_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_plenary_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_exact_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.signed_iterate_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.signed_shear_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AuditRank

Recorded native audit SHA-256: `ca6aabd3d6033101039b37a3499273d2dea20d6daaa106cce65d9c89c50b0b37`.

```text
'PositiveQuadratic.chain_principal_twos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_rank_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.chain_principal_rank_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.plenary_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.polynomial_relation_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.bounded_of_monic_train_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_iff_noQuadraticCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.System.monic_train_sharp_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.original_9_3_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.sharp_with_exact_principal_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'PositiveQuadratic.square_no_monic_train' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-checkout replay and independent external checker runs have not been performed.


## Principal-rank and full homogeneous monic identity (five additional modules)

For the fixed-basis nonnegative rational quadratic and linear coordinate multiplication of the previous artifact (no constants and each output coordinate has nonempty support), actual polarized principal powers admit a monic identity on weight one if and only if there is no quadratic dependency edge inside a strongly connected component, if and only if there is a normalized monic plenary identity. The normalized principal identity is equivalent to the full homogeneous principal identity on all weights, including weight zero. For a monic principal relation of top zero-based index m>0 (human principal degree m+1, and human rank m+1 when minimal), the total degree of every coordinate of every weight-one plenary iterate is bounded by 2^min(n-1,m-1), where n is the number of weight-zero coordinates. Thus for minimal principal rank r=m+1, the rank-only bound is 2^(r-2) and the combined bound is 2^min(dim A-2,r-2) for n>=1. The native argument uses the exact no-cancellation degree recurrence for polarized principal multiplication, shift of the actual polynomial relation in a finite-dimensional degree subspace, attained maximum principal degrees and weights given by powers of two. Homogenization covers the zero-weight fibre via polynomial vanishing on all nonzero rationals. The earlier chain family attains the bound with exact minimal human principal rank n+1 and has a full homogeneous principal identity; the quadratic self-cycle lacks such an identity. This does not cover signed maps in general, constants or coordinates with empty support, or settle unrestricted Question 9.3.

Classical related prior: V. M. Abraham, [Linearizing Quadratic Transformations in Genetic Algebras](https://doi.org/10.1112/plms/s3-40.2.346), Proceedings of the London Mathematical Society (1980), Section 3, Theorem 2 and Proposition 1 on exponential weights for generic triangular genetic transformations. T. Smith, [Infiniteness and Boundedness in 0L, DT0L, and T0L Systems](https://doi.org/10.1007/978-3-642-37064-9_47), LATA 2013, studies boundedness/branching of parallel grammars, related to support-degree recurrences. These are prior on weighting and bounded branching mechanisms, not claims of having the exact present original principal-rank identity theorem. No priority claim. The original companion paper's unrestricted Proposition 3.5 gives the known plenary/local-finiteness equivalence.

Five new accepted modules and 30 exact prior source/object digests, pinned Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 29 standard-or-subset reports, 17 final independent audit statements; accepted worker time 24.502 s (all attempts 55.837 s), peak 1122 MiB, 7 diagnostic failures retained privately. Prior fifteen source bytes unchanged.

- Source-only archive 9d1aeb350dc5a38a114ed55c1a0cf2928f5c937316c2b0693c3528c0fa37d104; full native qualification b463fa3a0b232b01605ca2f185aa095a87c838fd9918fcbc8214665f4985e16d; exact qualification receipt e8bce3024b286afa7f2a5aff031f138e33cd3bd6e7cbc2ab63506bbd24243bc3.
- Five-module source archive manifest 0a8302fa8523b753e8f39a186fb6ffb9b513fd739efd3c1e831d4e13b3e8ae85; full archive manifest a78969e17a61bc71b03a62f7fc588460d7371ef80f522ddfffd8b7c907ad8122; inherited source/object manifest 68c07af21a9bc35b2ea09c8bd38d3c883ac1533f4e948b7c683da3ea6a51d906; accepted order 1798b7cdbbad1a5fc1373baab84d9260db1a3a2552b1755adfbd94dfc313e02c.
- Terminal source 2fa4fdd38f0ff2faad232a6352886ae8eff084665192d4b1b45e0f0ed8718f77; native object 4f3b22d1e1959bbc2fd4a0cfbc0acf0fc66c3cc0275716873cc1d4b3809ed995; accepted log 7787d25d6ed89c1856f49009c71416bb905dbfda7f904831325c76d3b19638a5.
- Final independent audit source 8adfe97eb5a772f736072ab931139aff7d1049f6c681e4fbeea506607b48feba; native object 644a607bae44017a5c989b10f8b43bae3ebd183d5af228ede74f057c37da6605; accepted log ce2bcf08e54f8a06ecbb9175640ed5679c135834571f4349f34b8ec9ec282139.
- Combined precise 20-source public manifest 70dbf82a81cb2db111bb1979d4f3247a14b7b4bdabe5f932ea453fc04c68c01b.

Terminal **PositiveQuadratic.System.homogeneous_rank_plenary_degree_bound**,
with **PositiveQuadratic.System.homogeneous_principal_iff_plenary**,
**PositiveQuadratic.chain_homogeneous_sharp** and
**PositiveQuadratic.chain_zero_weight_control**.
No fresh public-checkout replay or external kernel qualification claimed.


## Optional constants and zero coordinates (ten additional modules)

For arbitrary finite fixed-basis nonnegative rational polynomial maps of total degree at most two, constants and identically zero output coordinates are now allowed. Actual polynomial nonzero support and positive-degree support stabilize jointly at time T<=n-a, with n the coordinate count and a the final active (positive-degree) count. In the stable active graph, delete terms with a vanishing factor; a surviving quadratic with exactly one active factor gives an ordinary linear degree dependency, while a surviving term with two active factors gives two marked quadratic dependencies. The normalized monic plenary identity exists if and only if polynomial iterate degrees are bounded, if and only if this stable active support has no marked quadratic dependency inside a strongly connected component. The sharp uniform dimension bound for bounded degrees is 2^(n-1) when n>=1. A full homogeneous principal monic identity (including weight zero) instead exists if and only if the raw support has no internal quadratic dependency in an SCC (added linear self-loops for the old support nonemptiness API do not affect this criterion). It implies plenary boundedness, but the reverse fails: the literal map F(x,y)=(xy,1) has F²=F and a normalized monic plenary identity, but no homogeneous principal identity. In the principal case, for a positive top zero-based relation index m (human degree m+1), actual plenary coordinate degree <=2^min(n-1,m-1); for human minimal principal rank r=m+1 this gives 2^(r-2) and the combined dimension bound. The native proof uses attained maxima of principal polynomial degrees without assuming monotonicity once constants/zeros are allowed. Actual zero and nonzero constant support controls, generalized monic separation and literal embedding of the earlier exact-rank chain prove the exact scope and sharp dimension/rank bound. No unrestricted signed Question 9.3 claim.

Related classical prior: T. Smith, [Infiniteness and Boundedness in 0L, DT0L, and T0L Systems](https://doi.org/10.1007/978-3-642-37064-9_47), LATA 2013 (branching and mortality in parallel grammars); V. M. Abraham, [Linearizing Quadratic Transformations in Genetic Algebras](https://doi.org/10.1112/plms/s3-40.2.346), Proceedings LMS (1980), Section 3 Theorem 2 and Proposition 1 (exponential weights for triangular genetic maps). Zero coordinates are failed rather than empty productions in the grammar analogy. The present statement concerns exact support versus degree, the different live and raw SCC predicates, finite transient bound and principal-rank application. These earlier weighting and branching ideas are not asserted as new; no priority claim.

Ten accepted modules, including two earlier qualified Boolean support and independent support-audit modules and eight further modules, with all twenty prior source/object pairs (40 exact digests) retained. Pinned Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 29 ordinary standard axiom reports, 17 terminal independent statements. Successful worker time 44.387 s (all attempts 139.123 s), peak 1130 MiB, 11 historical diagnostic failures. No prior source modification.

- Source-only archive 6983981dd730ac7f9a38161496b71d0b39a8bb54b45e81da48dcafa46997a4b0; full native qualification 195207d770476ca0279577d8c6f51a3bdd4be64aec82c307ccf56dafdebd2150; exact qualification receipt 21484bdbc6143e6643731f100d1fd8b4b6cb4301ce0528dabc1948af71d58ce0.
- Ten-module source archive manifest e275edb2b046deaaf74feb83ce0fc83438d72a46f401ce47fa41ee9db4f44a0b; full archive manifest 21e69fcbf134c6b6fdf1b42b6486889a229f8d67c09acb443b4a23a1d712ab05; inherited source/object manifest 5824ebc384b32899202bb9fd3a2fb829237304930e1a1875e82884132683fb4c; accepted order 9f386cb314861ac011bb299eaba0ff7d7112660acb984cf8dba19840faa6d4b2.
- Final terminal/independent audit source 032cbf6120f131dbd2a3bd23369aff634a3580c072b6c9ed035617ebc2558305; native object 207853d5e0262c6801fe38927b767af9d0f48b1556f9408a72e0b6d98a608517; accepted log d52cd1c6360f24b14855979dbf138f3647b1266266dc92088d696f3ad527c8f7.
- Combined precise 30-source public manifest d8b9601539dca393567f6f5929c576d9dc8c7a771d13ac2de82fb436f6a913f3.

Final native statements: **PositiveQuadratic.ConstantsCandidate.RawSystem.original_rank_degree_bound**,
**original_plenary_dimension_bound**, **homogeneous_principal_iff_raw_noQuadraticCycle**,
**plenary_monic_iff_live_noQuadraticCycle**. Control **PositiveQuadratic.ConstantsCandidate.example_no_principal** and **example_plenary_monic** distinguish the two conditions.
No fresh public-checkout replay or external kernel qualification claimed.
