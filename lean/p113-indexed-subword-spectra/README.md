# Indexed subword spectra and original term symmetry

Original Dmitriy Zhuk [Universal algorithms for the Constraint Satisfaction Problem](https://arxiv.org/abs/2612.39321v2), §2.2 and Appendix A.3, including A.8–A.11. The source work concerns these exact combinatorial and algebraic refinements; the main CSP Question1 and general higher-order spectra are not claimed.

## Binary scope

For actual indexed binary subword decks using List.sublistsLen/count, native length spectra at orders one, two and three: for order three exactly n=0 or n=4r with r≥2, and for any k with 2^r≤k length divisible by 2^(r+1). Exact length-four exclusion and length12 witness; no dedup of equal subwords. Prior Zhuk Appendix A.3.2/A.9 and Thue–Morse concatenation credited. Not a full higher-order spectrum or original CSP Question1.

[P113Binary.native_spectrum_three](P113BinaryAudit.lean) / [P113Binary.native_power_necessary](P113BinaryAudit.lean) / [Exact native qualification](P113-BINARY-PUBLIC-VERIFICATION.json). 6 accepted source modules and 14 distinct explicit declarations with standard-three or subset axioms and zero sorry.

## Ternary scope

For arbitrary integer coefficients f, an indexed third-order exact ternary deck symmetric under the specified flip at every length-r word, with occupied support sums divisible by eight, forces the total coefficient sum even when r≥14. Native separate r14/r15 and period-four reduction for r≥16. This is a support-observation linear implication, not an arbitrary vanishing statement, complete term bridge (separate scope), sharp onset or full CSP result. Prior Zhuk A.10/A.11.

[P113Ternary.native_observation_even](P113TernaryUpper.lean) / [Exact native qualification](P113-TERNARY-PUBLIC-VERIFICATION.json). 5 accepted source modules and 12 distinct explicit declarations with standard-three or subset axioms and zero sorry.

## Term scope

Actual original Zhuk B_h = ZMod(2^h) × (Fin h → ZMod2), capped valuation and min-index bit correction, sole ternary operation, constant-free terms Tm r with literal globally equal modulo-N indexed decks. No order-one global symmetry for h≥2,r≥2, no order-two for h≥3,r≥4, no order-three for h≥3,r≥14. For h≥3,r≥1,N≥1 exact order-two existence iff r≤2 and N≥2, or r=3 and (N=2 or N≥4). The prior eventual finite arity result A.11 and A.8(1)–(3) are credited; no all-orders conclusion, A.8(4) or full original CSP Question1.

[P113Ternary.original_global_order_two_exact](P113GlobalTwoExact.lean) / [P113Ternary.original_order1](P113OriginalArity.lean) / [P113Ternary.original_order2_onset_four](P113GlobalOrderTwo.lean) / [P113Ternary.original_order3](P113OriginalArity.lean) / [Exact native qualification](P113-TERM-PUBLIC-VERIFICATION.json). 12 accepted source modules and 33 distinct explicit declarations with standard-three or subset axioms and zero sorry.

## Even-three scope

Actual original constant-free B_h terms: for h≥3, even r≥8, no order-three global modular symmetry (every positive original N, native statement under its own convention). This extends the order-three obstruction to r8,10,12 and higher even arities using six explicit comparison rows, prior eventual result. No odd9/11/13 or full higher-order exclusion.

[P113Ternary.original_order3_even](P113GlobalThreeEven.lean) / [Exact native qualification](P113-EVEN-THREE-PUBLIC-VERIFICATION.json). 2 accepted source modules and 8 distinct explicit declarations with standard-three or subset axioms and zero sorry.

## Seven-middle scope

At arity7 and N≥36 the middle projection is genuinely order-three globally modular symmetric for original B_h, any h, using finite indexed-deck middle-letter recovery and arbitrary alphabet map. First projection is not globally symmetric for any N over a nontrivial decidable alphabet; distinct words with equal indexed decks demonstrate the limitation. No universal sharp onset, no result for N<36, no odd9/11/13 classification or main CSP Question1.

[P113Ternary.original_order3_middle_seven](P113GlobalThreeSeven.lean) / [P113Ternary.first_projection_not_global_seven](P113GlobalThreeSeven.lean) / [Exact native qualification](P113-SEVEN-MIDDLE-PUBLIC-VERIFICATION.json). 2 accepted source modules and 13 distinct explicit declarations with standard-three or subset axioms and zero sorry.

Historical prior-source objects were reused by exact digest; the accepted source bytes are unchanged. Historical candidate comments and genuine false-check evidence retained by receipt, not uncompiled status. No private diagnostic source, generated object or raw log is published. Original Lean4.35.0 and Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679; no fresh public checkout replay.
