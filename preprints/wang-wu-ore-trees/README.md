# Prescribed odd-degree spanning trees and bounded legal routes

## Current editorial edition v0.3

[PDF](v0.3/paper.pdf) · [Editable LaTeX](v0.3/paper.tex) · [Bibliography](v0.3/references.bib) · [Version record](v0.3/VERSION.md) · [Proof and render evidence](v0.3/ARTIFACT.md) · [Render quality](v0.3/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.2/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


The Wang-Wu question asks about prescribing the odd-degree vertex set
of a spanning tree with degree bounded by three. Under the original
hypotheses, every pair of distinct nonadjacent vertices has degree sum
at least n+1, and the prescribed set S is nonempty and even. There is
a subcubic spanning tree whose odd-degree vertices are exactly S.

The original mathematical problem was already solved. The development
here gives an alternative local fork extension and transfer argument,
using the actual native graph and admissibility definitions.

For every legal degree-state route `Route G S U d W e k`
starting at an admissible state, the route length satisfies

```
2 * (k + 1 + #(settled G U d)) <= 3 * #S.
```

Here the settled count is the number of initial leaves with no
neighbor outside the tree. This bound applies to the defined legal
routes, not arbitrary edits. Under the graph and parity assumptions,
an admissible state can be completed along such a bounded route.

The charged-work theorem has the explicit additional hypothesis
work <= a*n^2 + k*b*n and concludes
2*work <= (2*a+3*b)*n^2. It is a conditional cost estimate,
not a proof of the concrete constructor's runtime or its per-round cost.

## Prior work

- [Wang-Wu, original Question 4.2](https://arxiv.org/html/2612.41223v1#S4.Thmtheorem2).
- [Previously public proof, 26 December 2026](https://github.com/ishanpakuwal/open-math-proofs/blob/bf5686004f06b5701a4b1942277782413994e729/ore-subcubic-trees/proof.md).
- Zackary Loevseth, [proof of the prescribed odd-degree result](https://hexagonmath.org/pdf/2612.09657v1),
  and [pinned upstream Lean development](https://github.com/ZackaryLoevseth/prescribed-odd-vertices-lean/tree/f22bd4e2e50ad8d8960b8489687caab82c13e7f5).

- [Nogueira, immutable independent proof and Lean development](https://github.com/nogueira6767/math-results/tree/1486a03d1014fad443e2b2b5ce4e659cd2a65e0d/odd-degree-spanning-trees), contemporary existence proof. The original unchanged source and a separate exact-statement import were independently verified at its own pinned Lean 4.37.1 and Mathlib version. This does not establish the written two-root lemma or compare the distinct legal routes and rebuilding operations.

## Formal proof

[Proof entry](../../lean/wang-wu-ore-trees/MathResearch.lean),
[bounded routes](../../lean/wang-wu-ore-trees/MathResearch/Rounds.lean),
[replay](../../lean/wang-wu-ore-trees/README.md) and
[verification](../../lean/wang-wu-ore-trees/VERIFICATION.md).
Lean 4.37.0-rc1, source version 2026-12-28.

## Technical note v0.1

[PDF](v0.1/paper.pdf), [AMS source](v0.1/paper.tex), [artifact](v0.1/ARTIFACT.md). Alternative argument for already solved Wang-Wu Question 4.2 and finite lawful route bound; conditional charged work only, not a general executable quadratic runtime proof, novel solution. Actual 6-page managed-cloud seal, not a newly claimed research manuscript or new proof.

## Technical note v0.2

[PDF (7 pages)](v0.2/paper.pdf), [AMS source](v0.2/paper.tex), [version](v0.2/VERSION.md), [artifact](v0.2/ARTIFACT.md). This revision adds contemporary attribution and the independent reproduction record, without changing our proof, route theorem, or conditional work bound. The original v0.1 and its archive remain unchanged.
