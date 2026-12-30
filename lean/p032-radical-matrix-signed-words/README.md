# Radical-matrix exactness and signed-word convolution

Original Dorian Kalir, Kory Pollicove and Ryan Watson, Systems of higher homotopies and Koszul homomorphisms, Definition5.1.3, Q5.3.9, preceding characteristic-two counterexample. Conditional finite algebraic obligations and explicit coefficient-test identities; no complete strictly Koszul presentation or rational counterexample.

[Original source](https://arxiv.org/abs/2612.39843v1).

## matrix

Conditional necessary rank filter in actual square-zero-extension radical-entry free coordinate matrices: exact adjacent positive levels imply p=e*q, and current exactness with injective residue J and strict reduced factorization implies v<=e*w. No actual full A-infinity resolution, strict Koszul presentation or rational counterexample.

[P032.matrix_rank_recurrence](P032RadicalMatrix.lean) / [P032.matrix_strict_rank_bound](P032RadicalMatrix.lean) / [Exact native qualification](P032-RANK-PUBLIC-VERIFICATION.json). 4 accepted source modules and 14 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

## resolution

Explicit finite split-coordinate exactness and d^2=0 over any field including zero ranks. Scalar-plus-tail projection is a surjective ring homomorphism; kernel augmentation and first positive exactness, with concrete noninjectivity. Not bundled infinite ChainComplex or quotient universal property.

[P032.splitMatrix_exact](P032RadicalResolution.lean) / [P032.splitMatrix_square_zero](P032RadicalResolution.lean) / [P032.radicalProject_surjective](P032RadicalQuotient.lean) / [P032.augmentation_exact](P032RadicalQuotient.lean) / [P032.exact_first_positive](P032RadicalQuotient.lean) / [Exact native qualification](P032-RESOLUTION-PUBLIC-VERIFICATION.json). 3 accepted source modules and 9 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

## signed-words

Finite integral signed interleaving, nonempty-head contraction, support length, odd self-shuffle cancellation, positive homogeneous weighted Dynkin prefix coefficient kernel and all-degree repeated-distinct-letter witness. Empty word guard; no PBW/primitive Hopf theorem, DGA or full original question.

[P032.Shuffle.contraction_leibniz](P032SignedShuffle.lean) / [P032.Shuffle.odd_self_cancel](P032SignedShuffle.lean) / [P032.Shuffle.poly_prefix_kernel](P032WeightedDynkin.lean) / [P032.Shuffle.dynkin_repeated_nonzero](P032DynkinWitness.lean) / [Exact native qualification](P032-SIGNED-PUBLIC-VERIFICATION.json). 4 accepted source modules and 14 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

## convolution

Signed finite unshuffle coefficient tests, signed reversal antiConv=0 for all nonempty words and weighted convolution equals the previous right-nested Dynkin for all words/tests. No generic Hopf, PBW, DGA or whole strictly Koszul question.

[P032.Shuffle.antiConv_positive](P032WordConvolution.lean) / [P032.Shuffle.weightedConv_dynkin](P032WordConvolution.lean) / [Exact native qualification](P032-CONVOLUTION-PUBLIC-VERIFICATION.json). 3 accepted source modules and 10 distinct new explicit declarations with standard-three or subset axioms and zero sorry.

Native accepted source bytes unchanged; diagnostic/rejected sources, generated objects and private raw logs excluded from public projection. Original Lean4.35.0 and Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679; no fresh public checkout replay.
