# Wild-matching Ramsey stability: density and pointwise subfamilies

For finite simple graphs H, let R(k) and W(k) be the original ordinary and wild-matching Ramsey numbers (a native maximum matching is wild). The original conjecture asks for W(k)=R(k)^{1+o(1)} for fixed connected graphs except three small paths.

For any nonbipartite matching-immune graph (deleting any matching leaves it connected), we prove W(k+1)>=2R(k)-1 and natural-density convergence of log W(k)/log R(k) to 1. In particular the fraction of indices with fixed positive relative defect tends to zero. This is not in itself pointwise convergence.

For the same matching-immune nonbipartite class with a one-vertex deletion leaving a forest on m>=2 vertices, the ordinary recurrence R(k+1)<=(k+1)(m-1)(R(k)-1)+2 gives pointwise convergence to 1 and relative log defect O(log k/k). The apex need not be universal. A concrete six-vertex graph with no universal vertex satisfies these native premises. The separate native finite same-colour transfer theorem uses explicit Ordered graphs, not an asserted equivalence for arbitrary block graphs.

Original problem: Crawford, Dawkins, Heath, Henderschedt and Schwieder, [Wild-matching Ramsey numbers](https://arxiv.org/html/2612.40025v1), Conjecture 2.2. Triangle-specific prior: Henry Chan Jung, [DOI 10.5281/zenodo.25630507](https://doi.org/10.5281/zenodo.25630507), author abstract only. General conjecture remains open; no publication priority claimed.

## Native formal artifacts

- [Original natural-density theorem](../../lean/p062-wild-matching-stability/WildRamseyOriginalDensity.lean) and [independent audit](../../lean/p062-wild-matching-stability/WildRamseyDensityAudit.lean).
- [Original apex-forest pointwise theorem](../../lean/p062-wild-matching-stability/WildRamseyApexForest.lean) and [nonuniversal six-vertex qualification](../../lean/p062-wild-matching-stability/WildRamseyApexAudit.lean).
- [Ordinary finite same-colour transfer](../../lean/p062-wild-matching-stability/WildRamseySameColour.lean).
- [Pinned replay](../../lean/p062-wild-matching-stability/README.md) and [actual verification](../../lean/p062-wild-matching-stability/VERIFICATION.md).

- [Wild-matching Ramsey stability for graphs with one feedback vertex, and a density-one result, v0.1 (PDF)](v0.1/paper.pdf) · [version and sources](v0.1/VERSION.md).

## Leaf extension

Original Crawford et al. Wild-matching Ramsey numbers, arXiv:2612.40025v1, §1 and Conjecture 2.2. Henry Chan Jung DOI10.5281/zenodo.25630507 publicly reports a triangle result (abstract checked; full text not checked). The original paper Theorem 2.5, Claim 1 uses low-degree peeling for a polynomial-growth transfer, allowing more colours. Our exact comparison keeps colour count unchanged. No priority claim.

Native graph G has nonempty induced seed H on C, each seed vertex has a seed neighbour, |G|>=2, and the remainder is built by LeafTail, adding one vertex with at most one earlier neighbour (zero permitted). This includes arbitrarily attached finite trees and possibly separate forest components. Exact ordinary same-colour bound R_H(k)<=R_G(k)<=[2*k*(|G|-2)+1]*(R_H(k)-1)+1 for k>=1, and W_H(k)<=W_G(k). For any embedded seed H satisfying the exact same-colour bound, an actual exponential lower bound on R_H and pointwise stability, native pointwise stability transfers to G. Hence arbitrary leaf attachments to the verified matching-immune nonbipartite one-apex-forest seeds satisfy the original limit. The larger G need not be matching-immune. This is not the full original conjecture. Native finite constructions: Paw (triangle plus edge 03) is not matching-immune yet has the literal original pointwise limit. Adding the extra edge 13 to its fixed seed extension is illegal. Zero attachments preserve both actual least numbers; single attachment iff at most one seed-neighbour.

Four new modules; independent audit imports all, with 18 standard axioms reports. No prior P062 module recompiled. Official small pinned Acyclic object closure restored after cloud snapshot rollback.

## Universal extension

Let finite H have order h>=2 and a universal root. Native Amalgam H G S U starts with an induced H copy; a subsequent H copy shares one vertex whose role was universal in a previously attached copy and is universal in the new one. Every other point is disjoint and every cross edge of the target is incident to the shared root. This is the explicit construction, not a general block-cut equivalence. Let g=|G| and c=(g-h)(h-1). The exact ordinary bound for k>=1 is R_H(k)<=R_G(k)<=(2*k*c+1)*(R_H(k)-1)+1, with W_H(k)<=W_G(k). A rooted H copy has |H|-1 outside points, every one adjacent to its universal root; a maximal disjoint pack at a poor root covers every rooted copy and deleting all root edges to the union destroys support permanently. Rich packs of size g-h+1 avoid all old points other than the shared root. Universal-role transposition preserves H adjacency. The actual native same-colour transfer and pointwise lemma now give all-index original stability transfer from every embedded stable seed with exponential ordinary lower bound, including the earlier verified nonbipartite matching-immune one-apex-forest seed. G itself need not have one feedback vertex or be matching-immune.

Actual native example: diamond H has two universal roles 0 and 1, no matching cut and one-vertex deletion to a tree. Chain on 10 points has three diamond blocks {0,1,2,3}, {1,4,5,6}, {4,7,8,9}. The two triangles 012 and 478 are disjoint. Formal chain_amalgam, chain_no_apex and chain_pointwise_original establish the actual original limit for this graph outside the previous single-apex sufficient class; diamond_not_u2 and nonuniversal_role_excluded are negative guards.

Original Crawford et al., Wild-matching Ramsey numbers, arXiv:2612.40025v1, §1 and Conj.2.2. The prior P062 leaf/apex scope is unchanged. Jung DOI10.5281/zenodo.25630507 publicly reports triangle results (abstract only verified); no priority/first-formalization claim. This is not the general conjecture, and does not claim a theorem for nonuniversal gluing or arbitrary overlapping blocks. Special bouquet sharper factor not formalized in this batch.

Five new modules with 17 independent actual standard-three axiom audit reports; 3 recorded failed diagnostics, no old module recompiled.

[Leaf ordinary bound](../../lean/p062-wild-matching-stability/WildRamseyLeafTransfer.lean), [leaf pointwise](../../lean/p062-wild-matching-stability/WildRamseyLeafLimit.lean), [paw controls](../../lean/p062-wild-matching-stability/WildRamseyLeafAudit.lean).

[Universal-role transfer](../../lean/p062-wild-matching-stability/WildRamseyUniversalLimit.lean), [ten-point chain control](../../lean/p062-wild-matching-stability/WildRamseyUniversalAudit.lean).

- [Wild-matching Ramsey stability: density, feedback vertices and rooted extensions, v0.2 (PDF)](v0.2/paper.pdf) · [version and sources](v0.2/VERSION.md).
