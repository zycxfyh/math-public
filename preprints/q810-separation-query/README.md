# A one-edge nearest neighbour in separation distance for recursively decomposable graphs

## Current editorial edition v0.2

[PDF](v0.2/paper.pdf) · [Editable LaTeX](v0.2/paper.tex) · [Bibliography](v0.2/references.bib) · [Version record](v0.2/VERSION.md) · [Proof and render evidence](v0.2/ARTIFACT.md) · [Render quality](v0.2/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.1/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


For finite labelled simple graphs on at least two vertices with a supplied recursive decomposition into disjoint unions and complete joins of empty or singleton leaves, a nearest distinct graph in separation-query distance is obtained by toggling one unordered edge. The comparison ranges over all distinct graphs on the same labels. The paper proves the result for the classical recursively described cograph family; the native terminal requires a supplied finite-depth split certificate and does not separately establish equivalence with general P4-free presentations. This is scoped progress on Conjecture 1 of Harviainen, Parviainen and Sharma; it does not resolve the unrestricted conjecture, characterize all minimizers, assert a numerical nearest-distance recurrence or address the directed Bayesian-network Conjecture 2.

## Research manuscript v0.1

[PDF](v0.1/paper.pdf) · [Editable LaTeX](v0.1/paper.tex) · [Bibliography](v0.1/references.bib) · [Version record](v0.1/VERSION.md) · [Proof and rendering record](v0.1/ARTIFACT.md).

The [immutable proof snapshot](https://github.com/zycxfyh/math-public/tree/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query), [terminal Lean theorem](https://github.com/zycxfyh/math-public/blob/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query/Q810Recursive.lean) and [native qualification](https://github.com/zycxfyh/math-public/blob/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query/NATIVE-PUBLIC-VERIFICATION.json) give the precise scope of the existing Stage 1–6 result. The [official Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53266633319/job/164957645325) compiled all 23 modules without reusing project objects and checked names, defining modules and axiom sets of 168 declarations before successful LeanChecker replay. This manuscript publication adds no proof source or research family.

Credits: [Harviainen, Parviainen and Sharma](https://arxiv.org/abs/2603.09563v1), Conjecture 1 and prior chain Theorem 2; [Corneil, Lerchs and Stewart Burlingham](https://doi.org/10.1016/0166-218X(81)90013-5), classical cograph decomposition; and the [October 2026 research packet](https://github.com/10m-u/open-problems-catalog/blob/8967f4f70776856b3dfc0b2494ed73167b15ee0c/solutions/packet-2026-10-05/bks_research_results.md), endpoint criterion and complete-multipartite overlap. Its reported finite checks have not been independently reproduced here. See the manuscript's contribution and AI disclosure and the repository [contributions](../../README.md#contributions) and [NOTICE](../../NOTICE.md).
