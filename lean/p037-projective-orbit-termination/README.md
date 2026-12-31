# Projective orbit termination in the F15 algebra

For any field K, on the specific original F15 projective orbit with nonzero r,s,k,l, starting from the scaled initial state, termination is equivalent to existence of d with s^(2^d)=1. This proves the exact projected orbit criterion in the specified family, with perpetual F7 and finite F3/F5/F17 controls. Not a general Engel, nil, Albert or full original conjecture statement; no generic first-zero timing theorem.

## Verification and source

[Native terminal](P037OrbitTermination.lean), [exact qualification](P037-PUBLIC-VERIFICATION.json). Seven accepted Lean source modules; 27 distinct catalogued standard-three-or-subset declarations, zero sorry. Actual false negative control rejected without object. Original compiler Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. No fresh public checkout replay.

Prior and original source: Naurazbekova and Umirbaev, arXiv:2612.39823v1, eq. 3.11 and 6.1, Lemma 6.1 and Theorem 6.2 ([paper](https://arxiv.org/abs/2612.39823v1)).


Current source compatibility: Lean 4.38.0-rc2 / Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc; [migration qualification](MIGRATION-438-VERIFICATION.json). Original historical qualification remains unchanged. No new mathematical results. The old literal false control again failed, text only.
