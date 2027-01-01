# Faithful trace and normalization conductor in dimension one

Let R be a one-dimensional Noetherian local domain, with fraction field K,
maximal ideal m, normalization B in K, and conductor c = (R : B).
Following Weaver, the faithful trace ftr(R) is the infimum of the trace
ideals of finite faithful maximal Cohen–Macaulay R-modules. The Lean
definition uses the actual local depth-one condition and annihilator zero.

## Question 5.1: equality of faithful trace and conductor

[Theorem](../../lean/p031-faithful-trace/OriginalWeaver.lean):
ftr(R) = c, without assuming that the normalization is finite.

For each integral b ∈ B, the finite monogenic overring R[b] is a
faithful maximal Cohen–Macaulay module. Its trace equals its conductor
by the denominator-clearing argument. Intersecting those traces yields
the full normalization conductor and the upper inclusion. For the
reverse inclusion, a nonzero conductor implies B is finite over R and
Dedekind; a nonzero functional on a finite torsionfree module exists
by clearing finitely many localization denominators. Multiplication
with an inverse fractional ideal transports the conductor into the
trace. If c=0 the reverse inclusion is immediate. An explicit depth
argument identifies the original finite faithful MCM family with the
finite nonzero torsionfree modules.

Prior to this proof, Faber's
[Trace ideals, normalization chains, and endomorphism rings](https://archive.intlpress.com/site/pub/files/_fulltext/journals/pamq/2020/0016/0004/PAMQ-2020-0016-0004-a004.pdf#page=11)
(2020), Proposition 3.1 (p. 1011), gives the trace–conductor identity
for finite birational overrings by the same denominator clearing.
Pérez and R.G., [Characteristic-free test ideals](https://arxiv.org/pdf/1907.02150#page=18)
(2021), Proposition 4.19, supplies the relevant lower containment in
MCM traces. The finite-normalization case follows directly from these
prior facts. The present argument handles arbitrary normalization via
the intersection of finite monogenic overrings and a complete native
formalization of the original definitions.

## Question 5.2: the one-dimensional Noetherian local domain dichotomy

[Theorem](../../lean/p031-faithful-trace/Q52HSMultiplicity.lean):
the set of natural-valued eventual constants of the actual m-adic
Hilbert–Samuel functions of quotients by finite faithful MCM trace
ideals has a greatest element **if and only if** B is finite over R.
When B is finite, the greatest value is attained by ftr(R); otherwise
the values are unbounded, already among finite monogenic overrings.

Every trace ideal in this family is nonzero, so each quotient has
finite length. Its actual m-adic function is identified via the
third isomorphism theorem with length(R/(I+m^(n+1))) and eventually
equals its finite colength. If B is not finite, c=ftr(R)=0. A bound
on all trace colengths would force a common power of m into every
trace by the length filtration and Nakayama, contradicting their
zero intersection. In the finite case the normalization itself is a
finite faithful MCM module, whose trace is c.

This settles the one-dimensional Noetherian local domain case in the
degree-zero quotient sense; general one-dimensional Cohen–Macaulay local
rings with zero divisors are not covered. In the nonfinite case the quotient at faithful trace zero is R,
which has infinite length and an m-adic Hilbert–Samuel function that
is not eventually constant. The actual multiplicity of R is not
asserted to be infinite. The unit-ideal quotient has value zero.
Higher-dimensional Question 5.2 is not addressed.

**Original source:** Matthew Weaver,
[On trace ideals and annihilators, arXiv:2612.39942v1](https://arxiv.org/abs/2612.39942v1)
(23 December 2026), Definition 4.12 and §5, Questions 5.1 and 5.2.

## Reproduce

Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
The [verification record](../../lean/p031-faithful-trace/VERIFICATION.md)
binds the 13 original Q5.1 and 7 incremental Q5.2 Lean modules.
Run with the exact official Mathlib cache and ordered native build.

```bash
(cd lean/p031-faithful-trace && lake update && lake exe cache get)
bash lean/p031-faithful-trace/replay.sh
```

## Technical preprint

[Version 0.1, 28 December 2026](v0.1/VERSION.md) -- [PDF](v0.1/paper.pdf), [Typst](v0.1/paper.typ), [AMS LaTeX](v0.1/paper.tex), [references](v0.1/references.bib).
