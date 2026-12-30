# Zelinsky's conjecture with nine distinct prime factors

Let n be a primitive non-deficient positive integer, so that
σ(n) ≥ 2n and σ(d) < 2d for every proper divisor d of n. Write
n = ∏ p_i^{a_i} with distinct ascending primes p₀,…,p₈, and let R = ∏ pᵢ
be its radical.

## Theorems

If n has nine distinct prime factors and 3 does not divide n, there
exists a prime factor p such that **p^(vₚ(n)+1) < 2R**. This is the
original strict prime-power bound with the divisor sum and full
factorization, not a squarefree approximation. The earlier known
even case is included.

If a nine-prime primitive non-deficient n violates that bound for
every prime factor, then the first two ascending primes must be:

- (3,5), with no additional gap constraint asserted here; or
- (3,7) or (3,11), with R − 2∏(pᵢ−1) = 3.

The three listed pairs remain unresolved. The theorem proves a
necessary condition for hypothetical counterexamples, not their
existence or exclusion, and does not settle the full nine-prime
or unrestricted conjecture.

- [Strict bound when 3 is absent](../../lean/zelinsky-nine-prime/BaseResult.lean)
- [Remaining-support classification](../../lean/zelinsky-nine-prime/TailResult.lean)
- [Original sigma and factorization bridge](../../lean/zelinsky-nine-prime/ZelinskyPrimitiveBridgeDraft.lean)

## Proof structure

The abundance-ratio identity and primitive-deficiency inequalities
produce finite cutoff conditions on the ordered prime supports. The
no-3 odd case reduces to least pair (5,7) and gap 1, 3 or 5, each
closed by a native finite certificate. The second theorem specializes
the gap condition at least prime 3, closes the ten tail-root cases
(including six split children for the more demanding root), and
combines four direct gcd exclusions with the original bridge. This
leaves exactly the stated necessary first-pair alternatives.

## Prior results

Joshua Zelinsky, [Must a primitive non-deficient number have a component
not much larger than its radical?](https://arxiv.org/abs/2005.12115v5)
(Conjecture 1; Proposition 6 covers the even case). Arnav Mittal and
Tony Newton, [Zelinsky's Conjecture for Numbers with at Most Eight
Distinct Prime Factors](https://arxiv.org/abs/2612.40701v1), 24 December
2026, establishes the result up to eight factors and includes analytic
reductions and certified computations. Their
[formalization repository at a077a272](https://github.com/Arnav-M10/conjectures/tree/a077a272cc7a640402c6050858fa2ff5c8e76b7a)
is a referenced prior result. The new Lean sources implement the
nine-factor definitions and proofs separately.

## Reproduce

Exact Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The [verification summary](../../lean/zelinsky-nine-prime/VERIFICATION.md)
records both native audit runs and exact source digests. In the same
pinned project, first build the 12 base modules, then the 18 tail
modules in the recorded order.

```bash
(cd lean/zelinsky-nine-prime && lake update && lake exe cache get)
bash lean/zelinsky-nine-prime/replay.sh
```

## Technical preprint

[Version 0.1, 28 December 2026](v0.1/VERSION.md) -- [PDF](v0.1/paper.pdf), [Typst](v0.1/paper.typ), [AMS LaTeX](v0.1/paper.tex), [references](v0.1/references.bib).

## Subsequent partial gap-three (3,11) refinement (source only)

Original primitive non-deficient natural n with exactly nine distinct prime factors and no prime factor p satisfying p^(v_p(n)+1)<2*rad(n): actual increasing support and exact value/prime membership/coverage start (3,5), (3,7) with gap3, or (3,11) with gap3 and fourth-prime prefixes (3,11,13,17), (3,11,13,19), (3,11,17,19). Sixteen small child continuations certified empty, three exact next-prime lists, generic partial head rule; three large retained prefixes not certified empty or realizable. No full nine-factor conjecture, earlier (3,5)/(3,7) retained. Prior Mittal-Newton arXiv2612.40701v1 Sections 2-3. [New original terminal](../../lean/zelinsky-nine-prime/Q11Refinement.lean), [sixteen exact certificates](../../lean/zelinsky-nine-prime/Q11PartialCertificates.lean), [qualification](../../lean/zelinsky-nine-prime/Q11-PUBLIC-VERIFICATION.json). Existing v0.1 manuscript unchanged.
