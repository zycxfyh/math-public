# Conditional discrete honeycomb factors

Original Shanshan Wang, The honeycomb inequality for regular polygonal norms, Theorem8.1 and Question1. Prior nonquantitative improvement, scalar area bounds and Petty equality limitation credited. Exact conditional numerical factors only, not a geometric witness or proof of the open honeycomb conjecture.

[Original source](https://arxiv.org/abs/2612.40015v1).

## finite

Under explicit finite side-count, area and per-cell lower-bound assumptions, two rational factors 99743/100000 and 1247/1250 bound the total perimeter proxy; the second needs A6<=9w/8. First strictly exceeds the Wang radical factor. Synthetic sample validates finite scalar hypotheses, not geometric realizability.

[P045.factor0_strictly_improves_wang](P045MixedScalar.lean) / [P045.finite_factor0](P045FiniteFactor.lean) / [P045.finite_factor1](P045FiniteFactor.lean) / [Exact native qualification](P045-BASE-PUBLIC-VERIFICATION.json). 5 accepted source modules and 19 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

## abstract-sharp

Under the explicit finite numerical side/area hypotheses, exact abstract admissible factors A=(sqrt(3)+2)/sqrt(14) and B=(2sqrt(3)+2)/sqrt(30), B requires A6<=9w/8. IsGreatest proofs for the abstract Type0 finite factor predicates; E=0 numerical witnesses at (4,8) and (4,7,7), reject any greater factor. Prior Petty equality implies these particular profiles are not geometric realizations; no geometric sharpness or unconditional tiling theorem.

[P045.finite_exactA](P045ExactFactors.lean) / [P045.finite_exactB](P045ExactFactors.lean) / [P045.exactA_greatest](P045ScalarSharpness.lean) / [P045.exactB_greatest](P045ScalarSharpness.lean) / [Exact native qualification](P045-SHARP-PUBLIC-VERIFICATION.json). 3 accepted source modules and 22 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

## mean-rate

Conditional finite numerical Wang Eq1.4 accounting bounds with positive radius and growth: mean>=L-L*C/((Omega/2)*R), eventual lower L-epsilon for every epsilon>0. Explicit rational factor0 and factor1 consumers. No native actual tiling/geometry, topology, real Filter.liminf theorem, or sharp geometric bound.

[P045.mean_rate_from_accounting](P045WangMeanRate.lean) / [P045.eventual_lower_of_rate](P045WangMeanRate.lean) / [P045.factor0_original_epsilon](P045WangMeanRate.lean) / [P045.factor1_original_epsilon](P045WangMeanRate.lean) / [Exact native qualification](P045-RATE-PUBLIC-VERIFICATION.json). 2 accepted source modules and 12 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

Native accepted source bytes unchanged; diagnostic/rejected sources, generated objects and private raw logs excluded from public projection. Original Lean4.35.0 and Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679; no fresh public checkout replay.
