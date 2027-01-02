# Erdős #938: a finite interval of powerful numbers

## Current editorial edition v0.2

[PDF](v0.2/paper.pdf) · [Editable LaTeX](v0.2/paper.tex) · [Bibliography](v0.2/references.bib) · [Version record](v0.2/VERSION.md) · [Proof and render evidence](v0.2/ARTIFACT.md) · [Render quality](v0.2/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.1/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


A powerful number has every prime divisor p appearing with p^2 also
dividing the number. In the closed interval

```
L = 10000000000000000001
U = 10001000000000000000
```

there are exactly 343,536 powerful numbers. No three consecutive terms
of the original powerful-number sequence all lying inside the interval
form an arithmetic progression. The statement concerns actual
consecutive sequence terms (native Nat.nth), not arbitrary triples;
it does not exclude triples crossing either boundary.

The proof uses the unique a^2 b^3 representation with squarefree b,
complete row certificates and an exact strictly sorted list.
Compositional ordering/boundary certificates prove the adjacent
sequence property and connect it to the original prime-factor
predicate.

## Sources and prior work

- [Erdős Problem 938](https://www.erdosproblems.com/938),
  [original Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/938.lean),
  and [powerful/full predicate](https://github.com/google-deepmind/formal-conjectures/blob/fd5c0ab5d1a77c2dfc6bd1102e40a350e6a02965/FormalConjecturesForMathlib/Data/Nat/Full.lean).
- Fabián Arévalo, [A census of consecutive powerful numbers, to 10^19](https://fabianarevalo.com/powerful-progressions),
  reports 346 progressions, 16 primitive, below the earlier horizon.
  The interval here begins immediately beyond 10^19.
- Wouter van Doorn, [Three-term arithmetic progressions of consecutive powerful numbers](https://arxiv.org/abs/2605.06697)
  (May 2026), gives an infinite family of powerful-number
  progressions without a general consecutiveness guarantee.

The bounded interval result does not establish the unrestricted
finiteness or infinitude question.

## Formal proof

[Original finite result](../../lean/erdos938-finite/Count938Data/Result.lean),
[original predicate and nth bridge](../../lean/erdos938-finite/NthBridge.lean),
[independent audit](../../lean/erdos938-finite/Audit938.lean),
[replay](../../lean/erdos938-finite/README.md) and
[verification](../../lean/erdos938-finite/VERIFICATION.md).

Source version: 2026-12-28, Lean 4.35.0.

## Technical note v0.1

[PDF](v0.1/paper.pdf), [AMS source](v0.1/paper.tex), [artifact](v0.1/ARTIFACT.md). Exact closed interval [10000000000000000001,10001000000000000000] contains 343536 powerful numbers with no internal consecutive AP3; no boundary-crossing or unbounded finiteness conclusion. Actual 4-page managed-cloud seal, not a newly claimed research manuscript or new proof.

### Additional computational precedent (30 December 2026)

Iulian Robert Andrei's [5 December 2026 public census](https://github.com/IulianRobert94/erdos938-consecutive-powerful-ap) reports 521 triples below 10^23. The two adjacent entries in the [sorted raw list](https://raw.githubusercontent.com/IulianRobert94/erdos938-consecutive-powerful-ap/main/analysis/all_triples.txt) bracket this exact closed interval: the preceding triple ends at 9,725,255,995,990,185,800 and the next begins at 10,052,888,427,354,326,400. The numerical absence of an internal AP is already covered by that computational census. Our separate contribution is the native Lean local certificate of the count and exclusion, including the original consecutive-enumeration bridge, not a new numerical discovery or proof of unbounded finiteness. The archived v0.1 proof and PDF are unchanged.
