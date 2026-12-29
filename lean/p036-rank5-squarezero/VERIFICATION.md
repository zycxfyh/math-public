# Native kernel verification: rank-five square-zero codimension-one subcase

Let K be a field of characteristic different from two and three, V a finite-dimensional K-vector space with a genuine commutative K-bilinear multiplication m and multiplicative linear weight omega. Assume that the algebra is generated under arbitrary nonassociative products by a weight-one element E, and satisfies a principal train identity of rank at most five. Write N=ker omega. In addition assume an E-stable subspace W of N with W*W=0 and N*N contained in W, and dim(N/W)=1. The native theorem uses an explicit complement vector to express this last condition. Over the algebraic closure L of K, it constructs an L-bilinear algebra model of the same dimension, an injective spanning K-to-L semilinear map preserving multiplication, weight and E, and an actual Gonshor canonical basis with the image of E as its first weight-one vector. The reversed weight-zero indexing in the native flag gives exactly the triangular conditions of Definition 2.2. No infinite-field premise is required in the stated restricted theorem. This proves the codimension-one square-zero-ideal subcase of Question 5.13, not the arbitrary q>=2 or unrestricted rank-five claim.

Actual pinned Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc; 19 accepted
native modules, 127 accepted standard-or-subset axiom
reports including 20 independent terminal
audit reports. Successful worker 64.93 s; total
worker 118.605 s, peak 987 MiB, 16
actual failed diagnostic attempts retained only privately. Positive
rank-five and generation controls, negative rank-six and nongeneration
controls, and separate noncube rank-five and nonassociative generation
controls were accepted by the native kernel. No external model, solver,
native_decide or fresh public-checkout replay claimed.

Exact artifact SHA-256:

- Source-only archive 04795bd7aa771058105a13f209580d4326ba8af0ca5a8716f499b99d19ae42bb; full actual qualification 2a473b58c8e2f6d398da5e7730536e8d4b21cc7f0a44368e89b0cc45247aef93; original native receipt cee54a78156db47150b5601b771abe28f5130dfcb4db5fbfe987d1f630942f62.
- Original source manifest 9bece39bf57aa21fde3b670e45662ca43055d1b9b322e3a2d68ac549928dd5b8; historical compiled-object manifest 5dbf45b011728b7f77b12591ade5da859b8daff0353ea1c2a6909b7efc856160; actual original build order 877488ada6b619b2187a6c609f556a7e194d97f1b4e7e77e67ed056a98754e21.
- Terminal source f2f4aeb004b2a74e6db4e57f09820ffc4ea083e7fc6dc29d6b28a71cccaf5082, object 401d6e6dd89d56c72cacda2a0d6620c1a7f91c549c397b5c5184ef9e93e6a69b, log 175acaea5e7a3975d2381610953f91f58d593ea6b5470b79ba088bec94a4d62b.
- Independent audit source 5d310b2f6a77180259c55604f8b79020cdc7b05c805a26a3f19254e68e6c37f8, object 210ba8d8376478e1616967daed07d144faf369489e6411941268077f4db463d0, log 5db4926a175a8181fff4cbf8012cb6112fac437cf451122d9367c8e7ca32a6e4.
- Public precise source manifest 9bece39bf57aa21fde3b670e45662ca43055d1b9b322e3a2d68ac549928dd5b8; raw 19 exact source bytes match both official archives and D accepted sources.

Terminal `RankFiveCanonical.original_gonshor_after_algebraicClosure`.
The original Question 5.13 is open in general. The unrestricted Statement
of Holgate is already refuted by the original authors in higher ranks;
the rank-five gap and previous ranks and dimensions are credited.
The original 19-module source archive projects the actual q=1 proof
closure only. The separate six-module obstruction below is a later
increment; it does not generalize the original canonical-basis theorem.


## Codimension-two Suttles subquotient obstruction (six additional modules)

For a separate codimension-two obstruction, let K be a field of characteristic different from two and three, U = K^2 in the specified coordinates, and W a K-vector space. Use the literal bilinear metabelian product formula on K x (U x W) and the first-coordinate weight. If the weight-one element (1,0,0) generates the algebra and its principal train rank is at most five, then the Suttles pencil [[0,x,0],[y,0,-x],[0,y,0]] cannot occur on a three-dimensional common invariant subquotient of W. The native theorem specifies injective and surjective K-linear maps intertwining the E-action on W and all pencil operators, and requires exact equality of the induced matrices in the displayed coordinates. The cubic relation forces the E-action on U to be scalar, contradicting generation of U from the one weight-defect vector. This rules out a specific obstruction in split coordinates only; it does not give a canonical basis for arbitrary codimension two, transfer an arbitrary ambient split into the displayed coordinates, classify all nilpotent pencils or solve Question 5.13.

The separately accepted six-module increment used the same exact Lean
4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 29
accepted axiom reports use only propext, Classical.choice and Quot.sound;
eight reports are from the final independent import. Actual accepted
worker time 21.096 s (all attempts
37.373 s), peak 800 MiB,
5 real failed diagnostics retained privately.
The two controls verify the scalar obstruction equation and detect a
specified nonscalar action. Those controls are not claims of an actual
monogenic counterexample. The original 19 source files are unchanged.

- Source-only archive c60f5b2814139f0b50977a132ce37ca16481a421c4a12a3100bc3a9d2793770f; full native qualification ca8d742d9ee3107ecbf37bcaf7627f9c1a5d03fa3a7b579ce01b5e3d6736f591; exact qualification receipt 23c5f93f6e2863bb2bb2579399ecdd17f8b2321a6eb94ce73a4be4fcfb8e9be8.
- Six-module source-archive manifest 1f887ee3e44b199734ceefa9b6c10e128b02b922ab9c1c3dc14033c8fb6ed413; full-archive manifest 08fbfee28c60673ba6266868f3d3196a3667ff4fdc04556d9fd81ce345e44191; accepted build order 7bbf879c625d99902193b4dd22ffe9371c88bdcf4c636f7cf6d7f1fd88c1b499.
- Terminal source ba6cf68ec110d9bdda039e9c2ecc2fb6263f90b6e7ebc44feb422021dee626dd; native object 8324de0f1fdeb21d007bda360191107991b8b19d0a64306c18ad89405fe43d14; accepted log a645bed57753a791626a1058695208e1cd70c71b3c34ee65722196eac283b21e.
- Independent audit source 3ee1f8fb325818eb396909d8d106b45be08ea1d3474d545ea75ff71654454d42; native object 85bef44360d8b1b107eebbb21abaa28bbe68fce72ccdbea87f1d303e5d206592; accepted log 0784546ec621c17a45babf894f41340a27f48c1fd3f947baf2bd7c2448ec0bfc.
- Combined precise 25-source public manifest 80a98231fec0bcf2875ede7682c401abdf5f93b355b8dc177737a61649ea5a17.

Terminal `RankFiveSuttlesOriginal.no_suttles_subquotient`.
No fresh public-checkout replay or independent external kernel claimed.


## Square-zero ideal of dimension at most three over an algebraically closed field (eighteen additional modules)

Let K be an algebraically closed field of characteristic different from two and three. Let V be any finite-dimensional K-vector space with a genuine commutative bilinear multiplication, multiplicative linear weight and a monogenic weight-one generator E; assume principal train rank at most five. Suppose a native submodule S of the weight-zero ideal N has dimension at most three, is E-stable, has S*S=0 and contains N*N. Then there is a Gonshor canonical basis of the original ambient algebra, preserving the chosen E. The native proof constructs a complement of S inside N and transports the full genetic flag back from the split coordinates. This is a condition on the dimension of S, not on the dimension of the whole weight-zero ideal or its codimension; no hypothesis that the ambient is initially split or explicitly coordinated is needed. The native proof uses rank-one common invariant flags, three-dimensional nilpotent-pencil normal form and the regular-pencil exclusion, and joins the flag of S with the generated quotient flag. It does not prove the scalar-extension transport of this new subcase from an arbitrary non-closed base field, that every such train algebra admits S, or general Question 5.13. The independent earlier codimension-one result after algebraic closure is unchanged.

The eighteen accepted modules use exactly Lean 4.38.0-rc2/
f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 83
accepted standard-or-subset reports include 12 separate split-field
audit statements followed by ten final arbitrary-ambient audit
statements. The latter rechecks four earlier controls. Successful worker
time 73.135 s (all attempts
191.398 s), peak 1207 MiB,
20 real failed diagnostic attempts retained privately.
Controls include a genuine rank-one operator, a bad cyclic orbit, a
nonzero regular nilpotent matrix and a lower-pencil non-triangularity
witness. These are exact operator controls, not global algebra
classification witnesses. All preceding 25 source bytes unchanged.

- Source-only archive 56674616599ef0a186fcf73fb2949e0a3a1dcb7c0b07e9c175d7ec5ff0eb94c5; full native qualification 3fd9c9a483c6406f4f62ffa7e7a128d7acde688246f2d049771ac9561803c5d6; exact qualification receipt 11fd8c85cf12a99ad61806d4b0fff426af01a7e6eff03bd8a22de76f101645d5.
- Eighteen-module source archive manifest 6cc74a8098494eb61e38fcf690212f92de6d2b7b2d77acd7ed526cc09c6a9b17; full archive manifest 5b1063fc8e8bd222c29e49eb462641f6925957bc55bb48c2c3706897d51a69b8; accepted order d11156d86b9a50534b94c7161a699fdce556b4653656351013a0318258bb7283.
- Terminal source 12fb61185a25ca347acb8952de09a9a9e4bec925fbc135d0d38a8f7e6215603a; native object 42e953d4e90c21ae06849bc2bb9ebfa42ba7e7e53789606b98fad05a9d9e93ba; accepted log 5c271448d63681134e70d4a5f1301b68309adbe7304a163e54c9cc34cab5e075.
- Split-field audit source 2eeb49c2fc6a2037de7061b3a1be65d8fe7f407c6165cadb6351cccda5fa0071; native object bdefd65c82f0605bb3f27d7b1c4166d009a14d45c99581104a7136035e53db54; accepted log b77c1b4f5ee6cbea0bee9d948f2765bfb4d6d380fa1a1d11f12071c36a9c09ee.
- Original ambient independent audit source a5e2c18ea7d3baa1a4d602632967663d28fa4bde32e0b66151c079dd6fc23017; native object f84fd67e37196d36c41773dff3ca3847cb15e867a50e5b0523f8a0f79650430f; accepted log 2377f56cd6c2ac115752b95e8dea1fab1f14cc5241a5a737569d07f238a251d4.
- Combined precise 43-source public manifest 2cbbc9aa33c72997ddcd6ae2d11de72dccf7a8232db49b75afeafc534df68bf1.

Terminal `RankFiveDimThreeOriginal.original_genetic_closed`.
No fresh public-checkout replay or external kernel qualification claimed.


## Arbitrary-ground-field extension for a square-zero ideal of dimension at most three (five additional modules)

Let K be any field of characteristic different from two and three, and V any finite-dimensional K-vector space with a genuine commutative bilinear multiplication, multiplicative linear weight and a monogenic weight-one generator E; assume principal train rank at most five. Suppose a native submodule S of the weight-zero ideal N has dimension at most three, is E-stable, satisfies S*S=0 and contains N*N. Then the theorem constructs an algebra over L=AlgebraicClosure K of the same ambient dimension and an injective semilinear embedding of V whose image L-spans the extension, preserving multiplication and weight. The extended stable square-zero submodule S' has dimension at most dim S, and the rank, weight-one generation and structural hypotheses persist, giving the actual Gonshor canonical basis with the extended generator E. No infinite-field hypothesis is used: the homogeneous train polynomial has degree at most five while the characteristic exclusion gives cardinality at least five; a homogeneous degree-at-most-cardinality evaluation lemma handles the finite field boundary before coefficient base change. The F5 controls verify the boundary and an actual rank relation transported to its algebraic closure; a nonzero homogeneous degree-six polynomial vanishing at every F5 point confirms why one cannot use unrestricted vanishing there. This establishes the arbitrary-ground-field version of the preceding closed-field square-zero ideal theorem, not the existence of such an S in arbitrary algebras or general Question 5.13. The earlier distinct codimension-one and Suttles obstruction cases are retained unchanged.

The five accepted modules use exactly Lean 4.38.0-rc2/
f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 26
standard-or-subset reports include eight final independent import
statements. Successful worker time 18.482 s
(all attempts 48.024 s), peak 1004 MiB,
8 failed diagnostic attempts retained privately.
All preceding 43 source bytes unchanged.

- Source-only archive 1c8b831f2af1069481d0cc4ae52c002485b2da04c2ed061f2346c2ad58c3c54c; full native qualification 6134c3c79a55c32ec4dbae5adf02c92de527e4b828cb80ed8b683c5d227d2f0b; exact qualification receipt ea82077fd7a91c460b920f747a8891a51d11e9ed16240424c1215c5245066e5d.
- Five-module source archive manifest 0348ceb7373d7fc54afcc84d98652fd6dbad6e88fa850a205cec57208ad6b867; full archive manifest 2bddefb4c23e2cf661888c473ec61dabf000261e18cdbd472f2f8cfcd92bc32f; accepted order f090f4f0f3b67d22e406328742e6c6494a1876918cbdb694c668d6f56137763e.
- Terminal source 0155a254d34f179136430a8306e35400a626f6ab4a56a11fd9f4ee7abaed588e; native object 44c338b1fee6dd0269e577dcb1bf4cb713286ef582e0d3df4aa0dbbe550f2718; accepted log 2d2ffbfd509dd9d6016515e95b4101af0f8834f9afbaba90f88fed72cb7cc492.
- Original independent audit source c4fafef085b2ec9077933e48e8a8c0198bb4fce5461b7ca87362e046d74412b4; native object 8d150f7e5d597afe34c4ec597718537bdc753f9f6f7df3678b890a2c99c41971; accepted log 57ed8dc533d777da92f73e0849b067d3a2f5f875b87d03d8bdfbb0bd24b6a89b.
- Combined precise 48-source public manifest 5decdc1a1613f49d8c913661cfce102d3c99bef725c39c7a2e58fff49ee62a14.

Terminal **RankFiveFieldOriginal.original_dim_three_after_algebraicClosure**.
No fresh public-checkout replay or external kernel qualification claimed.


## Signed family-flag plenary polynomial degree bound (four additional modules)

For the signed split metabelian coordinate multiplication on K x (U x W), with a genuine complete family flag on W preserved by the E-action and strictly lowered by the operators from U, every literal repeated squaring of a weight-one element admits actual polynomial coordinates of total degree at most dim W+1. The native proof constructs the coordinates from the flag and proves that evaluation is exactly repeated nonassociative squaring; its degree bounds follow by induction on the triangular polynomial recurrence (affine quotient coordinates, at most linear stable-square-zero coordinates with a strict staircase for the U-action). No positivity restriction is imposed. In particular, over an algebraically closed field of characteristic different from two and three, the native split monogenic principal train rank-at-most-five class with dim W<=3 has uniform plenary polynomial degree at most four by the preceding family-flag theorem. An explicit degree-four recurrence and the negative degree-at-most-three control use only the triangular recurrence guards, and do not establish sharp degree four for monogenic rank-five algebras. This is a formal corollary of the classical genetic recurrence, not a new general degree-bound claim, not an arbitrary-ground-field plenary transport theorem and not a solution of companion Question 9.3.

Classical prior: V. M. Abraham, [Linearizing Quadratic Transformations in Genetic Algebras](https://doi.org/10.1112/plms/s3-40.2.346), Proceedings of the London Mathematical Society (1980), pp. 346-363, Section 3 (weighted triangular coordinates) and Section 5 (quadratic linearization in a special one-dimensional product-ideal case); [the companion paper](https://arxiv.org/html/2612.40168v1), Remark 6.4 and Proposition 4.6(b). The native bound is specifically the family-flag dimension estimate with literal squaring semantics; no priority claim.

The four accepted modules use exactly Lean 4.38.0-rc2/
f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 16
standard-or-subset reports include seven final independent import
statements. Successful worker time 14.464 s
(all attempts 26.934 s), peak 947 MiB,
4 failed diagnostic attempts retained privately.
All preceding 48 source bytes unchanged.

- Source-only archive f084120e30cdcb83a1d0fa4ebdd27a4934c1963299753cea5c3ef46ea7c4ad57; full native qualification bb7028525544c8ea52852a01ab48036369ae85a79ea05b0420c3571bf4f16898; exact qualification receipt d285607eeefcf596adba533461188fe8049d3d6270a2fff96634392d1a20dc3a.
- Four-module source archive manifest 2a34ed6fe8ddc6030bbf3caede9f8a4acd3a1c5e00125f82dc49601bf5e5b386; full archive manifest 35cc6d61ffc159ad1625a1f7428d96aff6c26ac434c8319303146e9eaf6632aa; accepted order bac9592059a7348ad93b538872fb7163ec9e15ca3d9cb06fb7b60af15cb5fbd4.
- Terminal source 4c61fe73eb49dbd67d44c339e634e461f8c9c62ee0480bf12fdd80afb6178cda; native object 94e524f7f0428633220e08a26b2ab4caa7158b2a676dd791e1ef7999e01b7031; accepted log 3a989ce6d7ae7261df1eb72307446b373b1f627cff4f9ec27544cf52eab60984.
- Original independent audit source dcf32eb151716faa4aed4c5d20a0fe60f79441b344d8538de68363e80e3ef857; native object fb5faeb057e9e292069461969918bb24f84d5462a213757f6570649625d88b00; accepted log 544a92ed4fef95bd28a460169b078de22ed110c694551993a6efdc1c50f899b6.
- Combined precise 52-source public manifest 59610def5e4348c3c8c5d7161f789b07fb314795bb7468a956904acd6d6381bf.

Terminal **RankFivePlenaryBound.rank_five_dim_three_plenary_bound**,
with generic **RankFivePlenaryBridge.flag_plenary_degree**.
No fresh public-checkout replay or external kernel qualification claimed.


## Monogenic codimension-one, dimension-three square-zero ideal: degree three (nine additional modules)

In the codimension-one split metabelian multiplication table K x (K x W), over an algebraically closed field of characteristic different from two and three, suppose dim W=3, the distinguished weight-one element generates the algebra, and the principal train rank is at most five. With T the action of the quotient lift n on W and w0=n², the native original-table theorem proves T²w0=0. The proof normalizes the generator defect and excludes the regular orbit w0,Tw0,T²w0 using the cubic train relation, actual coordinates in an orbit basis, polynomial factor elimination and the full invariant flag. The second native theorem uses this obstruction to exclude the only possible degree-four chain in the literal squared-coordinate recurrence, and constructs a W basis and actual polynomial coordinates evaluating to every repeated squaring of weight-one elements with all total degrees at most three. No coefficient sign, zero-constant or extra commutation assumption is made. Separately, a five-dimensional rational algebra with e²=e+u, eu=u/2, u²=w1, u w1=w2/2, e w1=w3 and all other products zero has independently checked original Conditions, dim W=3 and dim N/W=1, a genuine monogenic weight-one generator and exact minimal human principal rank five (least zero-based TrainAt parameter four). Its actual squaring recurrence has degree at most three and reaches degree three at the second iterate. This is an explicit rational witness, distinct from the earlier degree-four triangular recurrence control which was not claimed monogenic. The new native upper theorem is closed-field and split q=1, dim W exactly three; arbitrary-ground-field plenary transport, all quotient dimensions, arbitrary W dimension, nonmonogenic degree-three bounds and general companion Question 9.3 are not asserted.

The nine accepted modules use exactly Lean 4.38.0-rc2/
f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. Actual 34
standard-or-subset reports include eight final independent import
statements. Successful worker time 38.562 s
(all attempts 106.883 s), peak 1147 MiB,
17 failed diagnostic attempts retained privately.
All preceding 52 source bytes unchanged.

- Source-only archive ec99216e7ecefee7d2ac3b07e45c4cbe22885d4934c5afd729e50e1f6bab0965; full native qualification 5918f4805151bea29de547f2c8cb6b36dd81adc0f3dd2f56ab5c21dc8a9d3cab; exact qualification receipt 51f7d8c5a30ab52e4b6a612a8434890c3073b6c33b5c84ec260c8ffd7e6c7381.
- Nine-module source archive manifest 345343ef7ddfd45679733edeed3670a606b2c80decc557ef22d73c5dcc718e6c; full archive manifest 58aea0f3f358abd4891f0b0fc511eafdbb8e93664ba46202dd3adcfc2acdb11a; accepted order cf8ef0ee6eef8ac8c220ed921a3362ce34ab32660334e1bf879ee0373687f957.
- Original-table obstruction source aab0927693535a4e9c36c4500332e5830dd6b2ab27ccaf03f4359ca738c7e4e2; native object 4d412437f0c18e2803222210da17de2be5530f548972f25eaf980bda336d407b; accepted log f231c16ba7ddbda3fc4304c788fc6d70e8c0aa5168538485566dbee9c2974787.
- Terminal source c61638606254d14f3d57ad98aaf1a9081602ed1445ba018398306325ffe53033; native object e3137d1e76fca5c73de9def029da468d2c99248351d8b9a85cf51079691936e8; accepted log 70847e30de87c067a011e398ff600e0137d7c40249187d13b68b9e110b8c131c.
- Rational witness source fc21b7329cd9adbafc5844b3b7984182f43a0862f7f20ab391e86e6cbd85a747; native object 2a71f477e8ae81573a4b05e7f049b4c8a95bf60f54a667e97d5adf39aebe6531; accepted log 05e2cd4d1903cca07778230d92579b4d3713ab66c6eaa4476b2915b6d9af1f97.
- Original independent audit source 7827675ca4ef693c9b181c6ed3a1938b395229f3cccb6cd27279909cd7161ea0; native object 39f1e2f2b83b29c87cc5911e4940b28d3841d6bccb260fa63bf5f715c83b1843; accepted log 32aa55bd2609c4f2750fcb832aa9bb2883a1ca11c9ea5a2e22a04545733de2c9.
- Combined precise 61-source public manifest 0959468e3bf2e0dce7a9214340e682fffa6a7ef592c54ebf757aa6af11c98dc3.

Terminal **RankFiveSharpThreeBound.monogenic_dim_three_degree**,
with **RankFiveSharpThreeObstruction.monogenic_dim_three_square**
and **RankFiveSharpThreeWitness.actual_degree_three**.
No fresh public-checkout replay or external kernel qualification claimed.

## Dimension-independent degree seven for the split codimension-one class

For an algebraically closed field K with 2,3 nonzero, arbitrary finite-dimensional W, the literal split-coordinate Table multiplication on the original q=1 space K x (K x W), with genuine Generated by the original weight-one generator and RankAtMostFive principal train hypotheses, has coordinate polynomials for every literal weight-one repeated-square iterate of total degree at most seven, in one fixed ordinary basis. The theorem does not assume positivity, commutation, normalization or a specified spectrum of the endomorphisms. It is a dimension-independent upper bound for this split codimension-one stable square-zero class, not a sharpness claim, not every rank-five algebra, and not an arbitrary-ground-field/ambient transport theorem for degree; the prior separate ground-field theorem concerns geneticity.

The actual original table and rank relation imply A^4=0 and an affine relation; normalization is an explicit invertible linear frame preserving monogenic generation, and scaling words transports the result back. On the normalized model, the cubic relation yields P(B)^2=0 for a quadratic polynomial P using generation of W from the two initial source vectors and stability. The quotient identity P(B)A=-C(B)P(B), together with the quadratic-square and nilpotence identities, implies two A letters with arbitrary intervening B powers put every vector in ker P(B). That stable subspace is split into the distinct-root and repeated-root cases of the quadratic. Native projector relations in the distinct case and nilpotent-shift/flag and coefficient relations in the repeated case annihilate every word with at least four A letters there. Thus six A letters anywhere in an arbitrary word vanish on the full W. In the actual squaring recurrence, the quotient coordinate is affine in the initial scalar and the W source terms have degree at most two. Expanding true linear part 2B+2xA, discard terms only when the sixth A would occur by the proved word annihilation. All surviving coordinate polynomial terms have degree at most 2+5=7; native eval equals the original literal repeated square at every step. Independent negative controls show isolated nilpotence or quadratic identities do not suffice, together with true word-zero controls and separately earlier exact rational rank-five degree-three witness. The separately stopped degree-four witness is not included as verified. This is an upper estimate; optimal dimension-independent degree remains open.

21 accepted native modules (preceding 61 retained), exact Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. 67 standard/subset reports including 13 final independent statements; 21 historical failed diagnostic attempts kept privately. Green time 66.129s, total 214.096s, peak 975 MiB. Source-only SHA 1dc5219f6e984cef0dc652cb984e2f9f6578db7ea743970c3e212cb5e05c5c62, full verified SHA 67074c2c47010e1a9518405881837ad3021195be79a54a8e2cf6ad485aa8c2a1, receipt ceb06cb086ba7be5bde1f04f79bb924caf7c1af99256ac3e2eb75cc52acb9cd2; source/full manifests e1cf7c22b42cc12bd95d8399f3bd9bcf2d3b8dc383722d6a62329c15b357005e / 8054a6a9a0fbfecfcf445d3a30abd91d84b0c83b0415a6bb378e494c8f31ba8b. Actual terminal source 822ae0cadce1d6e0453d85c0dc890f213619fc179015e231e94f95c230cfe23d; independent source 3493a61c708fab11f978781b5ccc5fbffd92c204bb507b35ec0b9914e34e76fc, object 1cacd11f1dad134a2e92825d072b5806b3df31a005d4a60bea0688b44e9e9f79, log 918ddda90a38a50bde39fca0e7f2109eb38a0f6106ca56ac1aae9c5b4d9742df. Combined 82-source manifest 707b45aef3d959554782c79b30b883a3da152e623905782b67f30a7ed5b3854c. Actual final theorem RankFiveQ1OriginalDegree.original_degree_seven. Native word and literal polynomial evaluation, not unrestricted signed Q9.3 or all Q5.13. No fresh public checkout replay or external checker claimed.

## Original ambient and any-field degree-seven theorem

In an arbitrary finite-dimensional ambient vector space V over any field K with 2,3 nonzero, the original RankFiveOriginal.Conditions on multiplication, weight, generator E, quotient lift N and stable square-zero submodule S impose the codimension-one split geometry, commutativity, baricity, N-square containment, genuine monogenicity and principal rank at most five. The actual literal ambient repeated-square iterates of each E+u*N+w, w in S, have polynomial coordinates over K of degree at most seven in one fixed basis of S and the scalar u. There is no algebraically closed or infinite-field premise, nor a bound on dim S. This transfers only this class, not unrestricted signed Q9.3, all rank-five algebras, or an optimal degree claim.

The actual split basis equivalence and original multiplication transport identify the ambient algebra with the genuine table. For a table over K, its native product basis and extended coordinate multiplication agree with the earlier coefficient-identity base-change construction by bilinear extensionality. The actual principal rank identity and generated span thus extend to AlgebraicClosure K, irrespective of whether K is finite. The verified six-A word zero relation holds after this extension and descends by injectivity of the extended linear endomorphisms. The original-field polynomial word expansion then gives every literal squared iterate with degree at most seven directly over K, not merely a polynomial function selected by finite-field interpolation. The fixed original basis of S reconstructs the ambient vectors exactly via the split equivalence. The independent import verifies a genuine monogenic finite field F5 example with nonzero S and rank at most four in the native indexing, and recalls the negative control of a nonzero homogeneous degree-six polynomial vanishing at all F5 points. No premise of monogenicity or characteristic is dropped.

4 accepted native modules (preceding 82 unchanged), exact Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. 18 standard/subset reports including 11 final independent statements; 5 historical diagnostic failures kept privately. Green time 18.291s, total 37.186s, peak 1004 MiB. Source-only SHA 5ebba5494789a8cab542a21f0473f2cb7de2fdd826f6c46bda5a458400459da2, full verified SHA 0f313ffe7ce92a307a18afe4191f0247fc3efcbe52d8ab6910f7ee8f29efbae7, receipt ce8c94a3f22b541daf0873d0fbb23d2ade051ce515e58dcc3aeb78b12aa1c4a0; source/full manifests 8715e2cd04c7f01836208569a8b3bb692de0ffd4e0679a57d609fae48eaa7333 / 08120555fc6e0b24767c5cd79c07373507abb864b9ef3e8c0058a144a1614641. Actual terminal source 57a30b1be4dc853431066ec909d0dc562c5c93e4d3df1106e1ecb772c4ff0d30; independent source a6c25d4ef349dcf33c9a8369629e1dde654f0fb98d96bf917d7258242f10bd0d, object 02a9bdb692204344d98eb9fd9571da019637168ce6e2dda3dcadebd7d49215a4, log ecd18bbe067c1235ef529fa3b5177492eb7c4781a43367f09d38005f0cfb8a00. Combined 86-source manifest 94a7287a6b584f6fce247efc58f2064d5a16b34ac4886d36e057ba4e823cc828. Genuine final ambient_degree_seven_any_field. No fresh public checkout replay or external checker claimed.

## Explicit rational monogenic rank-five degree-four witness

An explicit rational eight-dimensional original commutative baric algebra is monogenic, has principal train rank exactly five (least TrainAt index four), a stable square-zero submodule S of dimension six in the weight-zero kernel with quotient dimension one, and native noncommuting multiplication endomorphisms. All literal repeated-square coordinate polynomials of weight-one inputs in the explicit basis have degree at most four at every iterate. The third iterate's actual z coordinate has degree exactly four, and every polynomial over Q that agrees on all weight-one inputs equals that quartic and has total degree exactly four. Thus no cubic representation is possible for that coordinate. The example disproves a dimension-independent bound of three in this monogenic rank-five codimension-one class. Together with the prior verified seven upper this places the optimal class-wide uniform degree between four and seven; it proves neither a universal four upper nor minimal witness dimension, nor unrestricted Q9.3.

The original eight-dimensional bilinear multiplication table is explicit, genuine span generation is proved by products of the weight-one generator, and the rank-four-index principal residual vanishes in all eight coordinates by actual polynomial identities; evaluation at the original generator rules out TrainAt index three and padding rules out every lower index. Native weight, commutativity, stability, square-zero and kernel-product laws and actual quotient dimensions hold. The signed coefficient recurrence in flag order z,a,p,q,v,w agrees with each actual square, hence every iterate. Coordinate degree budgets (4,3,1,2,1,2) and scalar budget1 prove the global upper for this example. The third z polynomial is 4*x^4 plus a remainder of degree at most3; the nonzero quartic monomial proves exact degree4. Infinite-field polynomial funext over Q identifies every polynomial function representing this actual output with the computed polynomial, excluding any degree<=3 alternative. An independent import checks original structure, exact rank, noncommutation and literal output; the mutation removing both symmetric negative n*p entries fails the claimed train identity on e+n. This is not a point-sample argument.

11 accepted native modules (preceding 86 unchanged), exact Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. 31 standard/subset reports including 10 independent statements and two subsequent literal-minimum terminal checks; 3 historical diagnostic failures kept privately. Green time 41.604s, total 69.505s, peak 920 MiB. Source-only SHA 60c424e0d0da267404f5c5930b9886a20529178603742dfab799b3e73c1ad45a, full verified SHA e8abff965acf661c24d7f2fde983c08e20165af448e8e073253cd88013873cce, receipt ac4dcecfefcf76ecafe51224ffa5421e7126d0704688f9093ffea8a26c79d49f; source/full manifests 69e96a562df7f89e28ef8d487be06684ed5288e5d32071d0f4c8753767e2b415 / 4d09f82713de172963d13d1df14f5ffee4820128b82429bd2f5ce080c7407f14. Actual terminal source 75032738ea7e7144f3bfd46b9ae33f96e72917625d4e80d2d6af45d70b9b0b66, object de8899b877f63ffc546217cfe05e2040d636a1177df15ba35a492861fd9f534d, log aad95ce82f2b21a5deeddbaa8e255aa886c1f94c700e757bbe9d36387aba1896; independent source 44a40ce13b1866f5a48e5273d7652b6f1563d21019661669ccb5aa7bae44f0e8, log 9b4fe05acadee5e5ae39df7793c7a731b57823197fd7822157f3e40ef0b415c1. Combined 97-source manifest ec677ce905ad7da1b74cc4c040e629f1d16eaacadbdcd07e2b073dad337798f2. Actual original-literal terminal literal_minimum_degree and no_cubic_literal. No fresh public checkout replay or external checker claimed.

## Distinct-root quadratic-tail conditional degree-four theorem

For arbitrary finite-dimensional W over an infinite field K with 2 nonzero, consider the actual original split-coordinate codimension-one square-zero Table and genuine Generated m, RankAtMostFive m weight. Assume the chosen CubicRelation d q2 q1 q0 has quadratic tail with two distinct roots r,s, namely q2+epsilon=-(r+s), q1+epsilon*(q2+epsilon)=r*s, r != s. Then all literal weight-one repeated-square coordinate polynomials have total degree at most four in a fixed ordinary basis, with exact actual evaluation. No assumption on dim W, not merely a normalized table. This is the distinct-root conditional branch; repeated roots, arbitrary-field sharp-four theorem and unrestricted Q9.3 are not established here. Prior original ambient arbitrary-field upper seven and rational required degree-four witness remain valid separately.

Normalize the actual monogenic algebra using the invertible frame, preserving the chosen cubic relation and genuine generation. Derive the full cubic coefficient, A^4=0, affine identities and P(B)^2=0 for the distinct quadratic P(T)=(T-r)(T-s), and construct native generalized spectral projectors P,Q,J. The one-A image lies in ker P(B). On that kernel, power splitting and alternating projector identities, with native continuation and full-block gates, show that every word with at least four A letters anywhere is zero. Coefficient identities for the two original source vectors, with the exceptional sum-one and other branches, prove every word with at least three A letters kills the quadratic seed w0. Transport the word equalities back to the original unnormalized table by scaling A and removing the A*d0 shift via the four-letter result. The actual literal polynomial term expansion now has degree at most 1+(number of A letters) for nonquadratic terms; the only higher-budget seed is w0, whose terms vanish at three A letters. This gives degree<=4 for every coordinate and all iterates, with exact evaluation in the original algebra. Native rational three-dimensional monogenic positive controls use two genuine chosen tail quadratics, roots1,0 and roots2,0, and mutating the constant coefficient to1 falsifies the actual relation at the generator. Not the still-unproved repeated-root branch or class-wide optimum.

17 accepted native modules (preceding 97 unchanged), exact Lean 4.38.0-rc2/f0762daa887268d43a6198ba4c4eed7f8e3ad59b and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. 50 standard/subset axiom reports including 24 final independent; 16 historical diagnostic reds retained privately. Green time 57.074s, total 114.347s, peak 910 MiB. Source-only SHA 3e35895e2a0161e1b2c5539d0f8461a2ff80d344acd720f4167e9a3781c4cf34, full verified SHA 56435d2dff75e72ee13f03e9566bf99746e252bfc48e44299aab04456b9a0b83, receipt 6aff4d702fc859dc964711530744879e2cc4ed59cfafb1466bd0331d99de1244; source/full manifests 04410fd4dc467fbe92da6ac466eaba0743a3caf0d074ae5fded27afca48449b2 / d3a31e521c3f6adb3248abfae087b4b82a7a212e2771523d38120d6b2e9a590c. Terminal RankFiveQ1DistinctDegree.original_distinct_degree_four source 5d84527a0b7c14041c3644c5e6be975797c445ea5a55a8f9e11d8dbe94ee60fd, independent source a2556b41bf097bfa2adfb9f5532e68516a995dfa7a40557d0142f26f89f1ff54, object d8fcb9b06a9697949154d85d28971f850bf6d2e308245a37acc26cb3c6c79486, log 0fa4c2bbff5d15494fd72cdb8d7b0b65f56c28bd749a8abbd2610393c9bed0ad. Combined 114-source manifest eb08da72da8b185b78fe3b924ed36a94f597eba76d70e91a481756888d2b4a58. No fresh public checkout replay or external checker claimed.
