# A sharp onset for the normal (6,5) monotonic sequence game

Research note, 28 December 2026.

**Original problem.** Tyler B. Hughes, *A Card Game That Changes on the
Integers: Monotonic Sequence Games on N and Z*,
[Hexagon Math 2612.05663v1](https://hexagonmath.org/pdf/2612.05663v1),
Section 6, question (2). Its established finite-deck threshold was at
most 90. [Companion page](https://mathdiscoveries.org/results/run-game-on-the-integers)
and [Zenodo DOI](https://doi.org/10.5281/zenodo.25154953). This identifier
belongs to Hexagon Math, not arXiv. Earlier theory: Albert et al.,
[Monotonic sequence games](https://arxiv.org/abs/math/0602630) (2009).
We use the author's exact original Lean game and certificate semantics,
at [RunGameZ commit 6a5ced7](https://github.com/mathdiscoveries/run-game-on-the-integers/tree/6a5ced7edf8e6040d5bdf36c3a82533d00639279).

## Exact result

Starting with an empty row, players alternately append distinct unused
members of an ordered finite deck. Forming an increasing subsequence of
length six or a decreasing subsequence of length five immediately wins;
if no winning move occurs before the deck is exhausted, the game draws.
Let W(n) denote the author's native `NormalWin 6 5 ([] : List (Fin n))`.

For every natural k, **(for every n ≥ k, W(n)) if and only if k ≥ 19**.
Deck size 18 is a draw (neither normal win nor normal loss). The
fifth-smallest opening card wins at sizes 19 and 20. The precise
[Lean theorem](../../lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean)
and [independent direct original statement](../../lean/hughes-normal65-onset/IndependentAudit.lean)
use the author's definitions without replacing them with an external oracle.
Only the finite-deck eventual-threshold subproblem is answered; this does
not classify all small n, solve other (a,d) games, or address the
remaining infinite-deck questions.

## Proof structure

For n ≥ 21, the author's two-sided SharpFin reduction and original
P-only soundness theorem reduce the tail to the finite root sizes
21–90. We generated a new winning strategy certificate with a rank-five
opening and checked its exact finite branches in the ordinary Lean kernel.
The resulting theorem `normal_6_5_fin_ge_21` is valid for all n ≥ 21
through the author's sharp cap transfer.

For n = 18,19,20, the original finite-label representation has exact
legal-move semantics. The new normal-game adapter checks loss
certificates and not-win certificates separately; terminal moves and
exhaustion cannot be confused. The verified losing positions after the
rank-five openings establish wins at 19 and 20. The non-winning certificate
and the absence of normal loss give a draw at 18. Combining these proves
the sharp eventual threshold in both directions.

## Verification and reproduction

Prior actual native proof compilation: Lean 4.35.0,
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; all 384 proof leaves
and 250,756 deduplicated child checks passed. The final build had
3,587 jobs, exit 0; an independent import checked the original statement
and draw. A corrupted tail witness (2065 at root size 21) was proved
false by `rfl`. The terminal theorems depend only on `propext`,
`Classical.choice`, `Quot.sound`. The
[verification receipt](../../lean/hughes-normal65-onset/VERIFICATION.md)
gives exact source digests and audit scope, without private logs or host
metadata. A subsequent [public replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464676920)
used the Lean 4.35.0 kernel. This archive has no separate external
checker or Lean 4.38 validation.

To reproduce, obtain a disposable upstream checkout (do not use a
working tree with personal modifications), the exact Elan toolchain, and
its pinned official Mathlib cache. For instance, from this repository:

```bash
git clone https://github.com/mathdiscoveries/run-game-on-the-integers.git /tmp/run-game-on-the-integers
git -C /tmp/run-game-on-the-integers checkout --detach 6a5ced7edf8e6040d5bdf36c3a82533d00639279
(cd /tmp/run-game-on-the-integers && lake exe cache get)
bash lean/hughes-normal65-onset/replay.sh /tmp/run-game-on-the-integers
```

The replay checks upstream and Mathlib commits and our exact source
manifest, refuses to overwrite differing source files, builds proof
shards in batches of at most two targets using Lake, then independently
imports the original statement. On cold systems, obtain the upstream
dependencies and official cache before replay; its existing Lake
manifest is the dependency authority. The public overlay contains only
445 verified Lean sources and the reproducibility instructions; neither
the raw witness-generation data nor an external solver is required to
check the proof. Follow [upstream setup](https://github.com/mathdiscoveries/run-game-on-the-integers/tree/6a5ced7edf8e6040d5bdf36c3a82533d00639279)
when dependencies are missing. The manual sequence uses the upstream checkout.
The public job builds the reachable prerequisites directly.

[Attribution and licensing](../../NOTICE.md).

## Technical preprint

[Version 0.2, 28 December 2026](v0.2/VERSION.md) -- [PDF](v0.2/paper.pdf), [Typst](v0.2/paper.typ), [AMS LaTeX](v0.2/paper.tex), [references](v0.2/references.bib).
