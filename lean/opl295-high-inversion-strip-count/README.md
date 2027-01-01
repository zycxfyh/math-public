# Fixed-inversion monotonicity in a guarded high-inversion strip

[Original problem](https://problems.talksofrecord.com/problem/asymptotic-growth-of-1324-avoiding-permutations/).

The literal finite `InvWord n k` type consists of permutations of `List.range n` avoiding 1324 and with exactly k inversions. Write `tri n` for the inversion maximum. Under `k ≤ tri n`, `2 ≤ m`, `m−1 ≤ n`, `n ≤ tri m`, and `m*(tri n−k+1) ≤ n+1`, a guarded insertion construction produces an injective map into `InvWord (n+1) k`; a common decoder and the noninversion complement preserve the exact count. Finiteness is proved using injective coordinates; `Nat.card` therefore measures the literal finite subtype. The final theorem states `avoidingCount n k ≤ avoidingCount (n+1) k`. The empty permutation count is one, and the numerical consumer `(n,k,m)=(5,10,4)` is audited. This is not the original global 1324 growth problem.

[Lead proof](OPL295StripCard.lean) · [Native qualification](NATIVE-PUBLIC-VERIFICATION.json). The exact source-only closure contains 13 successful Lean source modules; 6 catalogued declarations were previously native-audited, with standard axiom subsets and zero sorry. Historical qualification is not a claim that public clean replay has already run. Genuine rejected negative controls are not included in the successful source roster.

## Attribution notice

Independently authored Lean proofs using native APIs from the pinned Lean and Mathlib toolchains. Original OPL-000295, [Linusson–Verkama](https://arxiv.org/abs/2408.15075v2) and [Meng](https://arxiv.org/abs/2609.06717v2) are credited for the original problem and prior low-inversion and residual-region results; no third-party code, manuscript text or data is reproduced. No priority claim.
