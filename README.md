# Mathematics

[简体中文](README.zh-CN.md) · [Overview PDF](overview.pdf) · [Reading guide](preprints/README.md) · [Exact scopes](CONTENTS.md) · [Lean proofs](lean/README.md) · [Proof Atlas](atlas/README.md) · [History](history.md)

Which graphs have the most edges if you can travel from any edge to any
other in at most three steps, moving between edges that share a vertex?

<picture>
  <source media="(max-width: 600px)" srcset="atlas/figures/cayley-mobile.svg">
  <img src="atlas/figures/cayley.svg" width="100%" alt="Four extremal Cayley graphs. On 21 vertices, steps ±1 and ±6 or ±8 give 42 edges. On 38 vertices, steps ±1, ±7, ±11 or ±1, ±8, ±12 give 114 edges.">
</picture>

For **connected abelian Cayley graphs** the maximum is **42** edges at
degree at most four and **114** at degree at most six. The drawings show
all four maximizing isomorphism classes. The unrestricted Erdős problem
admits larger examples. [Read the result and prior work](preprints/erdos934-abelian/README.md)
or inspect the [degree-four](lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean)
and [degree-six](lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean) proofs.

## Start with a question

| Question | Result | Source |
| --- | --- | --- |
| [Which subsets of a four-cube need four hyperplanes?](preprints/p064-exact-cover4/README.md) | Exactly the 16 sets that omit a single vertex. The union must meet the cube in precisely the chosen set. | [Lean](lean/p064-exact-cover4/OriginalCover4.lean) |
| [When does the first player begin winning?](preprints/hughes-normal65-onset/README.md) | In the finite normal (6,5) game, 18 cards give a draw and every deck of at least 19 gives a first-player win. | [Lean](lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean) |
| [Which bipartite graphs are hardest to partition evenly?](preprints/p065-bipartite-profile/README.md) | The maximizing shore sizes can tie. For three equal parts and cubic cost, the answer changes between part sizes 621 and 622. | [Lean](lean/p065-bipartite-profile/ProfileRowArgmax.lean) |

[Browse by subject](CONTENTS.md) for the complete hypotheses, original
questions, previous results and evidence. The [reading guide](preprints/README.md)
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
[bilingual site](atlas/README.md) includes the PDFs and a local Lean
reader. Open **Trace module imports** to explore the 17 shortest paths
from `OriginalCover4` to `CoverTable`. Each step links to the exact
`import` line. Reverse the search to find files that import the table.

The site exports a
JSON catalogue, version-specific BibTeX and [changes since batch01](history.md).
The printable [English](overview.pdf) and [Chinese](overview.zh-CN.pdf)
guides show their research revision in the footer.

**Try a shorter cover.** Select [mask `0357`](atlas/COVERS.md) in the
four-cube experiment. The Lean row uses three disjoint traces. Two
planes through the origin give the same seven vertices. The supplemental
calculation compares the two rules on every subset.

## Verification

The [declaration catalogue](lean/formalization.yaml) records individual
Lean statements, dependency revisions and historical checks. Consult the
[proof groups](lean/README.md) and [replay guide](ci/README.md) to check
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
mathematical sources. [Batch01](history.md#batch01) has
[version DOI 10.5281/zenodo.25774139](https://doi.org/10.5281/zenodo.25774139)
and [series DOI 10.5281/zenodo.25774138](https://doi.org/10.5281/zenodo.25774138).
The version DOI covers only the archived snapshot.

See [CITATION.cff](CITATION.cff) and [attribution and licenses](NOTICE.md).
Upstream licenses remain in effect. Public access grants no blanket
redistribution license.
