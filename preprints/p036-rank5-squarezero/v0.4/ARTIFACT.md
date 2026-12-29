# Manuscript proof artifacts
Version 0.4, 29 December 2026. Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
[Immutable 220-source public proof and replay](https://github.com/zycxfyh/math-public/tree/bc93928bb10fbd8bd95540d349db67bef804880b/lean/p036-rank5-squarezero).
Combined source manifest SHA256 2f2595555148d14f303bf4f44bb8c028b78330b1c7b9ab3990604ddee3941faa; verification SHA256 4d6775ae25a4896568911cdc881dc357cae635602964c662bf9b7046b7bd64d7. Anonymous readback: 3437/3437 Git objects, six selected raw files. Fresh public checkout replay not claimed.

| Native theorem | Exact scope |
|---|---|
| RankFiveCanonical.original_gonshor_after_algebraicClosure | Original arbitrary finite ambient, stable square-zero hyperplane of the weight-zero ideal, characteristic not 2 or 3. |
| RankFiveSuttlesOriginal.no_suttles_subquotient | Split codimension two, specified common invariant subquotient impossible. |
| RankFiveDimThreeOriginal.original_genetic_closed | Stable square-zero ideal dimension at most three, arbitrary ambient over algebraically closed field. |
| RankFiveFieldOriginal.original_dim_three_after_algebraicClosure | Original arbitrary ground field, same-dimensional scalar extension preserving multiplication, weight and generator. |
| RankFivePlenaryBridge.flag_plenary_degree | Signed split table and common flag, degree at most dim W+1. |
| RankFivePlenaryBound.rank_five_dim_three_plenary_bound | Closed-field split monogenic rank at most five, dim W at most three, degree at most four. |
| RankFiveSharpThreeObstruction.monogenic_dim_three_square; RankFiveSharpThreeBound.monogenic_dim_three_degree | Closed-field split codimension one, dim W exactly three, degree at most three. Rational exact rank-five witness attains three. |

| RankFiveQ1AnyFieldDegree.ambient_degree_seven_any_field | Original arbitrary ambient and ground field, stable square-zero hyperplane of weight-zero ideal, exact degree bound seven for every polynomial square iterate, characteristic not 2 or 3. |
| RankFiveSharpFourOriginalLower.literal_minimum_degree; no_cubic_literal | Rational exact rank-five monogenic example with dim W=6, global bound four attained at third square, no cubic polynomial representative. |

Degree-seven split source archive 1dc5219f6e984cef0dc652cb984e2f9f6578db7ea743970c3e212cb5e05c5c62/full 67074c2c47010e1a9518405881837ad3021195be79a54a8e2cf6ad485aa8c2a1/receipt ceb06cb086ba7be5bde1f04f79bb924caf7c1af99256ac3e2eb75cc52acb9cd2. Ambient any-field source 5ebba5494789a8cab542a21f0473f2cb7de2fdd826f6c46bda5a458400459da2/full 0f313ffe7ce92a307a18afe4191f0247fc3efcbe52d8ab6910f7ee8f29efbae7/receipt ce8c94a3f22b541daf0873d0fbb23d2ade051ce515e58dcc3aeb78b12aa1c4a0; terminal 57a30b1be4dc853431066ec909d0dc562c5c93e4d3df1106e1ecb772c4ff0d30, audit a6c25d4ef349dcf33c9a8369629e1dde654f0fb98d96bf917d7258242f10bd0d. Degree-four witness source 60c424e0d0da267404f5c5930b9886a20529178603742dfab799b3e73c1ad45a/full e8abff965acf661c24d7f2fde983c08e20165af448e8e073253cd88013873cce/receipt ac4dcecfefcf76ecafe51224ffa5421e7126d0704688f9093ffea8a26c79d49f; 11 checked modules, 31 standard/subset reports, mutation negative. The earlier bound seven is intermediate; the new sharp bound four is proved below.


| Native theorem | Exact scope |
|---|---|
| RankFiveQ1DistinctDegree.original_distinct_degree_four | Infinite field characteristic not 2, split actual distinct roots of a specified cubic-tail quadratic, degree four. |
| RankFiveQ1SharpFourDegree.ambient_degree_four_any_field | Original arbitrary finite ambient and ground field, characteristic not 2 or 3, stated structural hyperplane class, all literal repeated-square evaluation polynomials of degree at most four in one fixed basis. |
| RankFiveQ1SharpFourLineLower.no_cubic_any_basis; actual_line_delta | Rational W6 actual original Conditions, no cubic representation in any basis of W for fixed E,N, fourth finite difference 96. Witness has no weight-one idempotent over Q. Sharpness in this stated structural class only, not an idempotent-restricted class or unrestricted companion Q9.3. |

17 distinct-root modules source archive 3e35895e2a0161e1b2c5539d0f8461a2ff80d344acd720f4167e9a3781c4cf34. 106 new universal-sharp-four modules, source archive 6ef0a46f8966dfe3e23c777bd3da1082862123132ecc277bdcec417995ded05e / full 19d5179bc540785f870ea03bdc609b26e2bba1af6ddf41060a2c79e32b840aa6 / receipt 309cca29fc412cf6bf0454ec1de1095537211f16713477504363d90f4d6a3abb; source/full manifests d42de034068fabccdb74c3ab7008933a1863e9d00156ac8e83b37eb399d3fb9c / 62ea761d5290271ce075bf7fb37a646802033a4cf3e447713787b48e51b3a0b7. Prior114 unchanged. 165 accepted standard/subset reports including 37 fresh independent. 85 contextual target identities, 2839 sparse terms, six exact coverage lemmas for all 127 Boolean words of length up to six; long-word truncation proved natively. No solver or floating-point row-space assumption. All polynomial evaluations are actual over original K, not a uniqueness assertion over finite fields.

Manuscript: MiKTeX 25.12/pdfTeX 1.40.28, native three passes with BibTeX 0.99e and two successful layout-only passes; final log has no unresolved references or overfull lines. BibTeX warning for missing page range in prior Mathes–Omladić–Radjavi citation; verified DOI retained, no invented page range. Installer and shell escape disabled. Alternate Typst binding 0.15.2, Pandoc 3.15 with explicit equation tags and native tables. Primary 28-page and alternate 26-page PDFs rendered and visually inspected, including enlarged certificate table. Citation helper passed six source records and ten citations per format.
