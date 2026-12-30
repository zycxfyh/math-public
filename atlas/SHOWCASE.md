# Mathematics

**[Open Proof Atlas ↗](https://zycxfyh.github.io/math-public/)** · [简体中文](SHOWCASE.zh-CN.md) · [Overview PDF](../overview.pdf) · [Papers](../preprints/README.md) · [Exact scopes](../CONTENTS.md) · [Lean proofs](../lean/README.md) · [History](../history.md)

Which graphs have the most edges if you can travel from any edge to any
other in at most three steps, moving between edges that share a vertex?

<p>
<a href="https://zycxfyh.github.io/math-public/cayley.html"><picture>
  <source media="(max-width: 600px)" srcset="../atlas/figures/cayley-mobile.svg">
  <img src="../atlas/figures/cayley.svg" width="100%" alt="Four extremal Cayley graphs. On 21 vertices, steps ±1 and ±6 or ±8 give 42 edges. On 38 vertices, steps ±1, ±7, ±11 or ±1, ±8, ±12 give 114 edges.">
</picture></a>
</p>

For **connected abelian Cayley graphs** the maximum is **42** edges at
degree at most four and **114** at degree at most six. The drawings show
all four maximizing isomorphism classes. The unrestricted Erdős problem
admits larger examples. [Read the result and prior work](../preprints/erdos934-abelian/README.md)
or inspect the [degree-four](../lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean)
and [degree-six](../lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean) proofs.

### Two clocks, one walk

Start at 0 on either 21-mark clock above. On **A** move ±1 or ±6, on **B**
move ±1 or ±8. Backtracking is allowed. Both have 440 ways home in six
steps. **Who has more after seven?** Pick one to play.

[A has more](https://zycxfyh.github.io/math-public/echo.html?k=7&guess=A) · [Still tied](https://zycxfyh.github.io/math-public/echo.html?k=7&guess=tie) · [B has more](https://zycxfyh.github.io/math-public/echo.html?k=7&guess=B)

<a href="https://zycxfyh.github.io/math-public/echo.html?k=7&amp;first=7&amp;pair=22#fold"><img src="../atlas/figures/clock-fold.svg" width="100%" alt="Two walks home. After the third step the running sum of the second signs reaches 1. Folding the rest takes the endpoint from +5 to −3. Open the fold."></a>

**[▶ Watch the proof in 96 seconds](https://zycxfyh.github.io/math-public/film.html)** · [Fold this walk yourself](https://zycxfyh.github.io/math-public/echo.html?k=7&first=7&pair=22#fold) · [Test your own rule](https://zycxfyh.github.io/math-public/echo.html#challenge)

Now hide the jumps. [Can you identify a clock with a single question?](https://zycxfyh.github.io/math-public/detective.html?n=25&k=7#board)
Try the same question on [22 sizes at once](https://zycxfyh.github.io/math-public/beyond.html).
Even a perfect score leaves room for a surprise.

<details>
<summary>Give the puzzle to an agent</summary>

> Find the shortest single question that works at all 22 known sizes.
> Build two connected clocks that agree on every length up to that one.
> Show me the first difference, both counts, and a record I can check.

[Local tools and reproducible examples](../atlas/echo/README.md#optional-local-tools) · [Build a counterexample in the browser](https://zycxfyh.github.io/math-public/beyond.html?k=17&limit=17#horizon) · [Lean proof for any limit](../atlas/echo/Horizon.lean)

</details>

## Find the missing hypothesis

**True or false?** A graph with at least 55 vertices, minimum degree at
least three and no induced claw must contain six mutually adjacent vertices.
A claw is a center with three pairwise nonadjacent neighbors.

<details>
<summary>Reveal a counterexample from the Lean project</summary>

Take fourteen disjoint copies of the complete graph on four vertices.
All 56 vertices have degree three. The neighbors of each vertex form
a triangle, and a clique can never leave its four-vertex block.

The missing condition forbids an induced pair of disjoint triangles
with no edges between them. Add it and the [six-clique theorem](../lean/p074-claw-seed-bound/README.md)
applies. [Inspect the Lean example](https://zycxfyh.github.io/math-public/clique.html).

</details>

<details>
<summary>What if the graph must be connected and have exactly 55 vertices?</summary>

<a href="https://zycxfyh.github.io/math-public/clique.html?five=1&amp;ring=1"><img src="../atlas/figures/clique.svg" width="340" alt="Eleven five-vertex blocks arranged in a ring. The two red triangles have no edge between them."></a>

Delete one edge in each of eleven five-vertex complete graphs. Join
each right endpoint to the next left endpoint in a ring. Every degree
stays four. A port's three internal neighbors form a triangle, and any
other vertex sees a clique missing one edge. Neither permits a claw.
No joining edge lies in a triangle, so the largest clique has size four.

[Check the 110 edges](https://zycxfyh.github.io/math-public/clique.html?five=1&ring=1).
This connected construction is a supplemental example checked in the browser.

</details>

[Try dropping a different condition](https://zycxfyh.github.io/math-public/clique.html?drop=claw) · [See all four experiments](https://zycxfyh.github.io/math-public/experiments.html)

**Take four questions to class.** Print the [English](../atlas/figures/challenges.pdf)
or [Chinese](../atlas/figures/challenges.zh-CN.pdf) cards on both sides of one
A4 sheet. Flip on the long edge and cut along the dashed lines. The answer
on the back opens a live experiment. Change a parameter and choose
**Save PNG** to share your own case with a QR code.

## Start with a question

| Question | Result | Source |
| --- | --- | --- |
| [Which subsets of a four-cube need four hyperplanes?](../preprints/p064-exact-cover4/README.md) | Exactly the 16 sets that omit a single vertex. The union must meet the cube in precisely the chosen set. | [Lean](../lean/p064-exact-cover4/OriginalCover4.lean) |
| [When does the first player begin winning?](../preprints/hughes-normal65-onset/README.md) | In the finite normal (6,5) game, 18 cards give a draw and every deck of at least 19 gives a first-player win. | [Lean](../lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean) |
| [Which bipartite graphs are hardest to partition evenly?](../preprints/p065-bipartite-profile/README.md) | The maximizing shore sizes can tie. For three equal parts and cubic cost, the answer changes between part sizes 621 and 622. | [Lean](../lean/p065-bipartite-profile/ProfileRowArgmax.lean) |

[Browse by subject](../CONTENTS.md) for the complete hypotheses, original
questions, previous results and evidence. The [reading guide](../preprints/README.md)
separates research manuscripts from technical notes and successive versions.

## Proof Atlas

Search by problem, MSC code or Lean name. Follow a declaration to its
source line. Try the four graphs, inspect any of 65,536 exact-cover
certificates or recompute a balanced partition with integer arithmetic.

From a full Git clone with Python 3.11+ and PyYAML, run

```sh
python -B -m atlas build
python -B -m atlas find CubeCover4.original_needs_four_iff --json
```

Open `_site/index.html` or `_site/index.zh.html` directly. The
[bilingual site](../atlas/README.md) includes the PDFs and a local Lean
reader. Open **Trace module imports** to explore the 17 shortest paths
from `OriginalCover4` to `CoverTable`. Each step links to the exact
`import` line. Reverse the search to find files that import the table.

Follow the [research log](https://zycxfyh.github.io/math-public/updates.html)
or subscribe to [Atom](https://zycxfyh.github.io/math-public/updates.atom).
Filter by project, [PDF edits](https://zycxfyh.github.io/math-public/updates.html?kind=pdf)
or [Lean files](https://zycxfyh.github.io/math-public/updates.html?kind=lean).
The site also exports a [JSON catalogue](https://zycxfyh.github.io/math-public/catalog.json),
version-specific BibTeX and [changes since batch01](../history.md).
The printable [English](../overview.pdf) and [Chinese](../overview.zh-CN.pdf)
guides show their research revision in the footer.

### The Seventh Light

Two mint pins are on lamps 2 and 4. Three corners of a rectangle light the fourth.
**Which pin would turn on 0 without touching it?**

<a href="../atlas/lights/PLAY.md"><img src="../atlas/lights/boards/start.svg" width="268" alt="Mint pins at 2 and 4, with 0 and 6 at the other corners of a square. Open the GitHub puzzle."></a>

**[Pin 1](../atlas/lights/PLAY.md#one)** · **[Pin 6](../atlas/lights/PLAY.md#six)** · [Play all 18 puzzles](https://zycxfyh.github.io/math-public/lights.html) · [How each solution is checked](../atlas/lights/README.md)

**Try a shorter cover.** Open [mask `0357`](https://zycxfyh.github.io/math-public/cube.html?mask=0357&mode=minimum) in the
four-cube experiment. The Lean row uses three disjoint traces. Two
planes through the origin give the same seven vertices. The supplemental
calculation compares the two rules on every subset. [Methods and data](../atlas/COVERS.md)

[Rotate the 0357 model on GitHub](../atlas/figures/cube-0357.stl) or
[select vertices in 3D](https://zycxfyh.github.io/math-public/cube.html?mask=0357&mode=minimum&view=3d).
Each trace contains three large beads and the same box. Count the box
once. Change the vertex set and export your own model as an STL file.

## Verification

The [declaration catalogue](../lean/formalization.yaml) records individual
Lean statements, dependency revisions and historical checks. Consult the
[proof groups](../lean/README.md) and [replay guide](../ci/README.md) to check
a particular commit. The browser experiments compute finite examples
without running Lean. Some applications have a separately identified,
uncompiled interface to an original library.

Zihan Xi maintains this collection. ChatGPT contributed to mathematical
research, proof development, checking and manuscript preparation.
Recorded Lean acceptance is specific to the stated hypotheses and pins.
Independent human review, mathematical priority and a fresh public replay
are separate questions.

## Citation and rights

Cite the manuscript version and exact proof commit, crediting the original
mathematical sources. [Batch01](../history.md#batch01) has
[version DOI 10.5281/zenodo.25774139](https://doi.org/10.5281/zenodo.25774139)
and [series DOI 10.5281/zenodo.25774138](https://doi.org/10.5281/zenodo.25774138).
The version DOI covers only the archived snapshot.

See [CITATION.cff](../CITATION.cff) and [attribution and licenses](../NOTICE.md).
Upstream licenses remain in effect. Public access grants no blanket
redistribution license.
