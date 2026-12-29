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
