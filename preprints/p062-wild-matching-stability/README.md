# Wild-matching Ramsey stability: density and pointwise subfamilies

For finite simple graphs H, let R(k) and W(k) be the original ordinary and wild-matching Ramsey numbers (a native maximum matching is wild). The original conjecture asks for W(k)=R(k)^{1+o(1)} for fixed connected graphs except three small paths.

For any nonbipartite matching-immune graph (deleting any matching leaves it connected), we prove W(k+1)>=2R(k)-1 and natural-density convergence of log W(k)/log R(k) to 1. In particular the fraction of indices with fixed positive relative defect tends to zero. This is not in itself pointwise convergence.

For the same matching-immune nonbipartite class with a one-vertex deletion leaving a forest on m>=2 vertices, the ordinary recurrence R(k+1)<=(k+1)(m-1)(R(k)-1)+2 gives pointwise convergence to 1 and relative log defect O(log k/k). The apex need not be universal. A concrete six-vertex graph with no universal vertex satisfies these native premises. The separate native finite same-colour transfer theorem uses explicit Ordered graphs, not an asserted equivalence for arbitrary block graphs.

Original problem: Crawford, Dawkins, Heath, Henderschedt and Schwieder, [Wild-matching Ramsey numbers](https://arxiv.org/html/2612.40025v1), Conjecture 2.2. Triangle-specific prior: Henry Chan Jung, [DOI 10.5281/zenodo.25630507](https://doi.org/10.5281/zenodo.25630507), author abstract only. General conjecture remains open.

## Native formal artifacts

- [Original natural-density theorem](../../lean/p062-wild-matching-stability/WildRamseyOriginalDensity.lean) and [independent audit](../../lean/p062-wild-matching-stability/WildRamseyDensityAudit.lean).
- [Original apex-forest pointwise theorem](../../lean/p062-wild-matching-stability/WildRamseyApexForest.lean) and [nonuniversal six-vertex qualification](../../lean/p062-wild-matching-stability/WildRamseyApexAudit.lean).
- [Ordinary finite same-colour transfer](../../lean/p062-wild-matching-stability/WildRamseySameColour.lean).
- [Pinned replay](../../lean/p062-wild-matching-stability/README.md) and [actual verification](../../lean/p062-wild-matching-stability/VERIFICATION.md).

- [Wild-matching Ramsey stability for graphs with one feedback vertex, and a density-one result, v0.1 (PDF)](v0.1/paper.pdf) · [version and sources](v0.1/VERSION.md).

## Leaf extension

Original Crawford et al. Wild-matching Ramsey numbers, arXiv:2612.40025v1, §1 and Conjecture 2.2. Henry Chan Jung DOI10.5281/zenodo.25630507 publicly reports a triangle result (abstract checked; full text not checked). The original paper Theorem 2.5, Claim 1 uses low-degree peeling for a polynomial-growth transfer, allowing more colours. Our exact comparison keeps colour count unchanged.

Native graph G has nonempty induced seed H on C, each seed vertex has a seed neighbour, |G|>=2, and the remainder is built by LeafTail, adding one vertex with at most one earlier neighbour (zero permitted). This includes arbitrarily attached finite trees and possibly separate forest components. Exact ordinary same-colour bound R_H(k)<=R_G(k)<=[2*k*(|G|-2)+1]*(R_H(k)-1)+1 for k>=1, and W_H(k)<=W_G(k). For any embedded seed H satisfying the exact same-colour bound, an actual exponential lower bound on R_H and pointwise stability, native pointwise stability transfers to G. Hence arbitrary leaf attachments to the verified matching-immune nonbipartite one-apex-forest seeds satisfy the original limit. The larger G need not be matching-immune. This is not the full original conjecture. Native finite constructions: Paw (triangle plus edge 03) is not matching-immune yet has the literal original pointwise limit. Adding the extra edge 13 to its fixed seed extension is illegal. Zero attachments preserve both actual least numbers; single attachment iff at most one seed-neighbour.

Four new modules; independent audit imports all, with 18 standard axioms reports. No prior P062 module recompiled. Official small pinned Acyclic object closure restored after cloud snapshot rollback.

## Universal extension

Let finite H have order h>=2 and a universal root. Native Amalgam H G S U starts with an induced H copy; a subsequent H copy shares one vertex whose role was universal in a previously attached copy and is universal in the new one. Every other point is disjoint and every cross edge of the target is incident to the shared root. This is the explicit construction, not a general block-cut equivalence. Let g=|G| and c=(g-h)(h-1). The exact ordinary bound for k>=1 is R_H(k)<=R_G(k)<=(2*k*c+1)*(R_H(k)-1)+1, with W_H(k)<=W_G(k). A rooted H copy has |H|-1 outside points, every one adjacent to its universal root; a maximal disjoint pack at a poor root covers every rooted copy and deleting all root edges to the union destroys support permanently. Rich packs of size g-h+1 avoid all old points other than the shared root. Universal-role transposition preserves H adjacency. The actual native same-colour transfer and pointwise lemma now give all-index original stability transfer from every embedded stable seed with exponential ordinary lower bound, including the earlier verified nonbipartite matching-immune one-apex-forest seed. G itself need not have one feedback vertex or be matching-immune.

Actual native example: diamond H has two universal roles 0 and 1, no matching cut and one-vertex deletion to a tree. Chain on 10 points has three diamond blocks {0,1,2,3}, {1,4,5,6}, {4,7,8,9}. The two triangles 012 and 478 are disjoint. Formal chain_amalgam, chain_no_apex and chain_pointwise_original establish the actual original limit for this graph outside the previous single-apex sufficient class; diamond_not_u2 and nonuniversal_role_excluded are negative guards.

Original Crawford et al., Wild-matching Ramsey numbers, arXiv:2612.40025v1, §1 and Conj.2.2. The prior P062 leaf/apex scope is unchanged. Jung DOI10.5281/zenodo.25630507 publicly reports triangle results (abstract only verified). This is not the general conjecture, and does not claim a theorem for nonuniversal gluing or arbitrary overlapping blocks. Special bouquet sharper factor not formalized in this batch.

Five new modules with 17 independent actual standard-three axiom audit reports; 3 recorded failed diagnostics, no old module recompiled.

[Leaf ordinary bound](../../lean/p062-wild-matching-stability/WildRamseyLeafTransfer.lean), [leaf pointwise](../../lean/p062-wild-matching-stability/WildRamseyLeafLimit.lean), [paw controls](../../lean/p062-wild-matching-stability/WildRamseyLeafAudit.lean).

[Universal-role transfer](../../lean/p062-wild-matching-stability/WildRamseyUniversalLimit.lean), [ten-point chain control](../../lean/p062-wild-matching-stability/WildRamseyUniversalAudit.lean).

- [Wild-matching Ramsey stability: density, feedback vertices and rooted extensions, v0.2 (PDF)](v0.2/paper.pdf) · [version and sources](v0.2/VERSION.md).

## Additive mixed structural transfer

Sequential actual sparse edge deletion on the same native host graph is exactly union of the bounded outgoing deletion covers. Therefore budgets c,d add, with the same palette, giving one factor 2k(c+d)+1 rather than the product of two transfer factors, strictly smaller when k,c,d>0; not a claim of optimality. For a native seed H with at least two vertices and a universal vertex, an explicit induced intermediate C formed by permitted universal-role amalgamations of copies of H, followed by actual LeafTail in target G, yields R_H(n)<=R_G(n)<=[2(n+1)b+1](R_H(n)-1)+1, b=(|G|-2)+(|C|-|H|)(|H|-1), at n+1 colours. The genuine Amalgam construction supplies the intermediate nonemptiness, size and no-isolate premises. If seed is nonbipartite and matching-immune, deleting one vertex produces a forest of at least two vertices, original log W/log R tends to one pointwise through both extensions. General stable seeds with native exponential ordinary lower bound also transfer. Target need not remain matching-immune. Not unrestricted original conjecture or all block-cut gluing.

Use exact native survive_union and card_union_le to combine the two sparse deletion certificates, then the prior same-palette transfer on that one union cover. Universal-role copy ensures no isolated vertices and a native embedding from seed into core and target; this discharges redundant intermediate assumptions. Native Amalgam isomorphism preserves roles, disjointness and permitted cross edges. The actual independent consumer of three diamond copies (10 vertices) plus one new leaf (11 vertices) verifies nonzero stages, budget27=9+18, same-colour bound and original pointwise limit. Negative controls reject the additional vertex with two earlier neighbours and strict factor improvement when one budget is zero.

[Native same-host sparse deletion composition](../../lean/p062-wild-matching-stability/WildRamseyDeletionCompose.lean), [original pointwise mixed transfer](../../lean/p062-wild-matching-stability/WildRamseyDeletionComposeFinal.lean), [actual eleven-vertex mixed consumer](../../lean/p062-wild-matching-stability/WildRamseyDeletionComposeAudit.lean). Subsequent verified increment to v0.2.

## Log-equivalence and fixed-degree polynomial subgraph sandwich

For genuine injective graph-copy embeddings H into G into F, not necessarily induced, if H has an edge, its original wild/ordinary log ratio tends to one and log R_H/log R_F tends to one, the original pointwise ratio for G tends to one. This is a conditional logarithmic sandwich with no structural assumption on G. Actual original thresholds are used at n+1 colours. A sufficient log-equivalence condition is a genuine copy H into F with R_F(n)<=c*(n+1)^d*R_H(n) for fixed natural c>0,d and actual exponential seed lower 2^n+1<=R_H(n). Native composition of two arbitrary such ordinary comparisons multiplies constants, adds exponents. The explicit same-palette structural mixed, leaf and universal-role transfer are applications. Not all of the original conjecture.

The copy inequalities and positivity of the original logs imply (B_H/A_H)*(A_H/A_F)=B_H/A_F<=B_G/A_G<=1; squeeze gives the native limit. Polynomial ordinary comparisons give a log defect bounded by (log c+d log 2+d log(n+1))/((n+1)log 2), which tends to zero against the actual exponential lower. The actual mixed nine-point graph omits vertex6 from the prior ten-point triple-diamond chain: two diamonds and a triangle. Explicit injective maps embed the diamond into it and it into the chain, or into the eleven-point mixed additive supergraph. Native pointwise limit holds in both sandwiches; independent actual negatives show nine vertices cannot be a full diamond amalgam by its cardinal congruence, and no vertex deletion leaves a forest because two disjoint triangles remain. These controls demonstrate scope beyond direct seed or homogeneous-amalgam premise. No old computation or graph search.

[Logarithmic sandwich](../../lean/p062-wild-matching-stability/WildRamseySandwich.lean), [fixed-degree polynomial scale](../../lean/p062-wild-matching-stability/WildRamseyPolySandwich.lean), [actual nine-vertex mixed graph and negatives](../../lean/p062-wild-matching-stability/WildRamseySandwichAudit.lean), [composition and mixed supergraph audit](../../lean/p062-wild-matching-stability/WildRamseySandwichFinalAudit.lean). Subsequent verified increment to v0.2.

- [Wild-matching Ramsey stability: density, feedback vertices and rooted extensions, v0.3 (PDF)](v0.3/paper.pdf); [version and sources](v0.3/VERSION.md).

## Independent feedback sets (v0.4)

For a finite nonbipartite matching-immune graph G with nonempty independent S of size s and a forest complement of size f>=2, the new common-neighbourhood argument establishes R_G(q)<= (4q)^s(f-1)(R_G(q-1)-1)+4sq+2 for q>=2. With C=4^s(f-1)+4s+1 it follows that R_G(q)<=C q^s W_G(q) and the relative log defect is at most (log C+s log q)/((q-1) log 2). The original pointwise limit holds, including K_{s,2,1} for every s>=2 whose deletion of any one vertex leaves a cycle. The K4 guard excludes it from this theorem; the unrestricted Conjecture 2.2 remains open.

[Exact public source and evidence](https://github.com/zycxfyh/math-public/tree/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438), [public replay](https://github.com/zycxfyh/math-public/actions/runs/53308514331/job/165090379186): eight new mathematical modules, 16 necessary ABI dependency snapshots, 76 audited declarations, no old 4.35 object reuse. Prior 37-source owner remains unchanged.

- [Wild-matching Ramsey stability: density, feedback vertices and rooted extensions, v0.4 (PDF)](v0.4/paper.pdf); [version and sources](v0.4/VERSION.md).
