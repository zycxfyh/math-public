# The height boundary for non-cancelling intersections

## Current editorial edition v0.3

[PDF](v0.3/paper.pdf) · [Editable LaTeX](v0.3/paper.tex) · [Typst](v0.3/paper.typ) · [Bibliography](v0.3/references.bib) · [Version record](v0.3/VERSION.md) · [Proof and render evidence](v0.3/ARTIFACT.md) · [Render quality](v0.3/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.2/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


The unrestricted Non-Cancelling Intersections (NCI) conjecture is known
to be false. This note records a verified structural positive result and
an independent formalization of the known counterexample boundary.

## Original semantics and positive theorem (height at most three)

The original problem asks when the union of a finite nontrivial
family of sets admits a guarded expression from its algebraically
non-cancelling proper subfamily intersections, using disjoint union
and subset complement. We use the inclusion-ordered intersection
lattice, whose top is the union. Height counts **strict order
edges**, not nodes. The ambient set is arbitrary; its members need
not be finite. Nontriviality means no original family member equals
its union. Empty intersections, top represented by the empty
subfamily, repeated values, and minimal point fibers are treated in
the original lattice construction.

[height3AmbientFamily](../../lean/nci-height3/Height3RawSubfamilies.lean)
proves that for any such family whose intersection lattice has
height at most three, a legal **left-linear** dot-algebra expression
exists. The Lean proof constructs the complete intersection lattice
from the ambient predicates. It computes the original Möbius
coefficients and legal principal-ideal toggles, with parity given by
the count of selected moves modulo two. The abstract
[finite bounded poset result](../../lean/nci-height3/Height3RawFamily.lean)
is also established. These are the original semantics, not a
restricted representation imposed as an additional hypothesis.
No fixed-polarity or exact-occurrence strengthening or unrestricted conjecture is claimed. The repository's version 0.2 is dated 28 December 2026. Wilhelm's subsequent [version 3](https://arxiv.org/abs/2608.27416v3), published 31 December 2026, Theorem 36, establishes the stronger exact Möbius-occurrence left-linear statement at depth at most three. Our earlier dated unrestricted-use existence proof is an independent concurrent formalization; the new literature subsumes its mathematical existence scope without retroactively predating it.

The proof distinguishes private/shared atoms in the incidence graph
of interior atoms and coatoms, handles the bottom Möbius coefficient
zero and nonzero separately, and uses bounded-prefix ordering and
count-preserving exchanges to obtain legal moves. It then transports
the principal-ideal expression to the original sets using minimum
intersection-node fibers.

## Height four: a known failure, independently kernel-verified

[height_four_counterexample](../../lean/nci-height4/Height4SharpDraft.lean)
constructs existentially an actual finite family of proper sets
covering its universe over the finite field ZMod 100003. Its full
intersection lattice has height exactly four, its original integer
Möbius assignment exists and is unique, and **no legal binary
dot-algebra tree, even without the left-linear restriction**, realizes
the union. The proof establishes the marking existence by exact
translation counts and integer incidence bounds, then excludes legal
trees with a residual argument. It does not enumerate an explicit
marking. Hence the positive height-three theorem cannot be extended
to all height-four intersection lattices. The counterexample is
a different independently machine-checked proof development of a
mathematical refutation already known from Wilhelm (2026).

## Prior research

- Antoine Amarilli, Mikaël Monet, Dan Suciu,
  [The Non-Cancelling Intersections Conjecture](https://arxiv.org/abs/2401.16210v1)
  (29 January 2024), §§2–3, 7: definitions and original conjecture.
- Hermann Wilhelm,
  [The Non-Cancelling-Intersections Conjecture Fails for Left-Linear Trees](https://arxiv.org/abs/2608.19414v1)
  (2026), §3: prior left-linear counterexamples and exact toggle semantics.
- Hermann Wilhelm,
  [Refutation of the Non-Cancelling Intersections Conjecture](https://arxiv.org/abs/2608.27416v2)
  (31 August 2026 revision), §2: already known arbitrary-tree
  counterexamples at height four; its note added acknowledges a related
  independent result by A. Walz. These mathematical results are properly
  prior to the present formalization.
- Hermann Wilhelm, [version 3 of the same preprint](https://arxiv.org/abs/2608.27416v3) (31 December 2026), Theorem 36: exact absolute Möbius-coefficient occurrence counts at depth at most three; Theorems 31 and 34 give further height-four counterexamples. This version appeared after the dated repository version 0.2.

The earlier [crown-free lattice discussion](https://cstheory.stackexchange.com/questions/45679/lighting-up-all-elements-of-a-poset-by-toggling-upsets)
(2019–2020) covers a structural special case with older toggle conventions,
and the 2024 paper's Fact 4.8 gives a prior zero-free case.
[Fabián Arévalo's 2026 note](https://fabianarevalo.com/nci-datrees)
also addresses unique-coatom cases and finite lattice census. These
are pertinent antecedents. The finite census was not rerun.

## Native source and replay

The [height-three native receipt](../../lean/nci-height3/VERIFICATION.md)
records core-only Lean 4.35.0 verification of 16 proof modules and
independent audit (242 declarations, 14 controls). The two original
statements and fourteen controls were also independently checked on
the same export by nanoda and con-ron (both accepted, both exact
negative controls rejected). The new [height-four native receipt](../../lean/nci-height4/VERIFICATION.md)
records 11 modules, twenty axiom reports, seven arithmetic controls
and three logical negative controls in Lean 4.35.0 with Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. It has not received a separate
external checker evaluation; do not transfer the height-three
external evidence to this result.

The original pinned sources are kept byte-identical, including any
historical Draft comments; the final actual kernel evidence is documented
above. No compiled objects, raw private logs, exports, or papers are
included. A fresh replay in this public repository has not yet been run.

Use the exact Lean toolchain installed through Elan. From the repository
root, run the height-three core proof on its own:

```bash
bash lean/nci-height3/replay.sh
```

To replay the height-four extension, use official Mathlib cache at the
exact revision (the small Lake project pins it). This script first
requalifies the shared height-three core sources, then builds the
height-four proof in its verified topological order with one Lean thread.

```bash
(cd lean/nci-height4 && lake update && lake exe cache get)
bash lean/nci-height4/replay.sh
```

[Height three](../../lean/nci-height3/) · [Height four](../../lean/nci-height4/) ·
[Attribution and licensing](../../NOTICE.md).

## Technical preprint

[Version 0.2, 28 December 2026](v0.2/VERSION.md) -- [PDF](v0.2/paper.pdf), [Typst](v0.2/paper.typ), [AMS LaTeX](v0.2/paper.tex), [references](v0.2/references.bib).
