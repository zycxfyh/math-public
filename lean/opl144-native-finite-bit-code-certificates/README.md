# Native quotient-field and rank-minimum certificates for a q-matroid direct-sum subproblem

[Original/prior 1](https://problems.talksofrecord.com/problem/representability-of-direct-sums-of-q-matroids/). Original OPL-000144 and prior Ceria–Jurrius direct-sum rank definition; own proofs with actual Lean4.38-rc2 and pinned Mathlib. Earlier bit-code pure Init proofs retained at same compiler pin.

Exact degree11 and13 bit-code computations, native polynomial and AdjoinRoot quotient field bridges, two dimension-four F2 subspaces with injective nonzero multiplication, and the literal Ceria–Jurrius direct-sum rank minimum for all specified submodules W and X: under CrossInjective the minimum agrees with K-span rank. No matrix basis GY^T transport, degree9/global minimum claim or general q-matroid representability theorem.

[Lead native theorem](OPL144RankAudit.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 12 exact accepted modules and 49 distinct audited catalogue declarations; standard axioms or subset, zero sorry. Actual false controls outside success builds.

- Scope opl144-native-finite-bit-code-certificates: 11 audit names; terminals mod11_irred_check, mod13_irred_check, all11_products_nonzero, all13_products_nonzero, all11_products_distinct, all13_products_distinct, count11_products, count13_products
- Scope opl144-native-quotient-field-product-submodules: 24 audit names; terminals OPL144.polyCode_encode, OPL144.qCode_mulCode, OPL144.irreducible11, OPL144.irreducible13, OPL144.nativeField11, OPL144.nativeField13, OPL144.native_finrank11, OPL144.native_finrank13, OPL144.native11_spaces, OPL144.native13_spaces, OPL144.codedSpaces_product_inj
- Scope opl144-native-ceria-jurrius-rank-minimum: 14 audit names; terminals OPL144.sumRank_least, OPL144.original_sum_rank_min, OPL144.native11_rank_min, OPL144.native13_rank_min
