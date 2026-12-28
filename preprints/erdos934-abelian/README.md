# Abelian Cayley graph extrema for Erdős problem 934

Let G be a finite additive abelian group and S a finite zero-free,
inverse-closed set of generators. Consider its connected simple Cayley
graph and suppose that the native line-graph distance is at most three
between every pair of edges. The exact extrema in this class are:

| Maximum degree | Maximum edges | All maximizing graph isomorphism classes |
|---|---:|---|
| 4 | 42 | Z/21, S = ±{1,6} or ±{1,8} |
| 6 | 114 | Z/38, S = ±{1,7,11} or ±{1,8,12} |

Both representatives in each row attain the bound. For degree four,
the counts of closed walks of length seven from a given vertex are
86 and 84, distinguishing the graphs. For degree six, bipartiteness
distinguishes one graph from the other, which contains an odd cycle.
The cyclic degree-six subfamily with three inverse pairs follows from
the same result.

### Proof

The universal-cover Lee-ball translate bounds limit the finite group
order. Decomposing the finite abelian group and partitioning generator
types reduces the remaining high-order possibilities to 26 exact group
cases. A missing relative shift witnesses failure of the line-distance
condition. The deterministic certificate covers the complete normalized
finite domain, with 33,112 rejection rows checked by the ordinary Lean
kernel. The independent optimized predicates have explicit soundness
proofs and equality with the normalized key domain. The actual native
graph upper bounds, attaining examples and nonisomorphism arguments
are combined into the exact maximizing classifications.

- [Degree-four upper bound and classification](../../lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean)
- [Degree-six upper bound and classification](../../lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean)
- [Finite group certificate aggregate](../../lean/erdos934-abelian/proof/Erdos934Cert/AllCriticalCases.lean)
- [Original native graph audit](../../lean/erdos934-abelian/proof/Audit934.lean)

### Relation to the original problem

[Erdős problem 934](https://www.erdosproblems.com/934) concerns general
graphs rather than abelian Cayley graphs. See also the [Formal Conjectures
original statement](https://github.com/google-deepmind/formal-conjectures/blob/78bcf84e15b11559ce3779efb0f01d0b6d608233/FormalConjectures/ErdosProblems/934.lean).
In the notation of Cambie, Cames van Batenburg, de Joannis de Verclos
and Kang, [Maximising line subgraphs of diameter at most t](https://arxiv.org/pdf/2103.11898v2#page=2)
(2021), h₃(Δ)−1 is the unrestricted maximum. Kumar, Mohar and Pragada,
[An improved bound for the strong clique index of graphs](https://arxiv.org/abs/2607.02698v1)
(2026), Lemma 3.1, give the degree-four Kneser graph KG(7,3) with
70 edges and line diameter at most three, so h₃(4) ≥ 71. In degree six the cited order-five projective-plane
incidence graph has 186 edges; subdividing one edge gives 187 with
line diameter at most three, so h₃(6) ≥ 188. Our exact restricted
extrema do not resolve these unrestricted values.

### Reproduce

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The [verification summary](../../lean/erdos934-abelian/VERIFICATION.md)
identifies the 169 exact accepted modules, certificate checks and
controls. Use the pinned [Lake project](../../lean/erdos934-abelian/lakefile.toml)
and official Mathlib cache; the replay builds one source module at a
time in the exact prior build order. Allow at least 8.5 GiB available
RAM for the larger certificate checks.

```bash
(cd lean/erdos934-abelian && lake update && lake exe cache get)
bash lean/erdos934-abelian/replay.sh
```

## Technical preprint

[Version 0.1, 28 December 2026](v0.1/VERSION.md) -- [PDF](v0.1/paper.pdf), [Typst](v0.1/paper.typ), [AMS LaTeX](v0.1/paper.tex), [references](v0.1/references.bib).
