# A finite counterexample to the single-edge nearest-neighbor conjecture for Markov networks

**Zihan Xi** — full-original counterexample manuscript, version 0.1, 2 January 2027

## Abstract

Harviainen, Parviainen and Sharma conjectured that, for an undirected graphical model, its minimum positive separation distance from other models on the same labelled vertices is attained by a single edge addition or deletion. We construct two distinct finite simple undirected graphs \(G,H\) for which the separation distance from \(G\) to \(H\) is strictly less than its separation distance to every single-edge modification. The construction combines a four-vertex path with two identical finite high-girth graph attachments. An exact finite calculation converts separation distance into component-size products under independent vertex retention. A finite path estimate bounds the cost of every edit within or between the attachments. The witness uses the ordinary unweighted separation metric and does not require any unproved girth hypothesis, infinite limit or exhaustive search over its vertices. This refutes Conjecture 1 of the original paper. The source-facing theorem has been checked in Lean and its local research registration and independent semantic review are complete; the proof sources are published and official Linux CI has accepted the source-facing result.

**Keywords:** Markov networks; separation distance; nearest neighbor; finite graph cover; vertex retention; formal verification.

## 1. Introduction and theorem

The separation distance of [1, §2] counts conditional-separation queries on which two undirected networks disagree. The maximum error tolerance for unique model identification is consequently related to the positive distance to the nearest competing network. Motivated by small experiments, [1, §3.2, Conjecture 1] proposed that a one-edge edit always attains that nearest distance. In the open-problems catalog [2] it is indexed as Q810. A previous report [3] gives an endpoint certificate, proves the one-edge property for complete multipartite graphs, and reports an exhaustive check through seven vertices; we have not independently reproduced those computational checks. These positive results are consistent with our counterexample. The earlier recursive split/cograph-type manuscript [4] in this research project proves a restricted-family nearest-neighbor result, not the unrestricted conjecture. The separate Bayesian-network conjecture has a related but different fixed-DAG counterexample [5]; the present argument is entirely undirected.

Let \(V\) be a fixed finite label set with \(N=|V|\ge2\). For each unordered pair \(\{u,v\}\subseteq V\) and conditioning set \(Z\subseteq V\setminus\{u,v\}\), \(u,v\) are separated by \(Z\) precisely when they lie in distinct components of the induced graph on \(V\setminus Z\). Write \(G[S]\) for an induced subgraph and \(u\leftrightsquigarrow_G^S v\) for connectivity in it. Thus, on replacing \(Z\) by its complement \(S\),

\[
 d(G,H)=\sum_{S\subseteq V}\sum_{\{u,v\}\subseteq S,\;u\ne v}
 \left|\mathbf1_{\{u\leftrightsquigarrow_G^S v\}}
 -\mathbf1_{\{u\leftrightsquigarrow_H^S v\}}\right|.
 \tag{1}
\]

The inner sum is over two-element subsets, each counted once. There are \(\binom N2 2^{N-2}\) queries. Distinct graphs have different query signatures: the query with retained set \(\{u,v\}\) detects adjacency. The finite optimization over distinct labelled graphs therefore has a positive minimum.

For distinct \(x,y\), put \(G\triangle xy=(V,E(G)\triangle\{\{x,y\}\})\). Our main result is stronger than merely producing a nearest graph which changes more than one edge.

**Theorem 1.** There exist finite simple undirected graphs \(G,H\) on the same set \(V\), \(G\ne H\), such that

\[
 d(G,H)<d(G,G\triangle xy)\qquad\text{for every }x\ne y\in V.
 \tag{2}
\]

The explicit full-sheet construction in this paper has
\[
 |V|=34\,q!+2,\qquad q=1+25\sum_{j=0}^{4491}24^j.
 \tag{3}
\]

Indeed, no graph obtained by one edge addition or deletion can then be nearest to \(G\), since \(H\) is a strictly better alternative. Here \(q=|B|\) is the word-set cardinality used in Section 4. The displayed size is that of the paper's explicit construction, not a minimal order. The Lean terminal statement is existential over finite label sets of size at least two; it does not assert this numerical size. Neither result asserts connectedness, an exact global minimum or a characterization of the minimizers.

## 2. Toggle distance as a finite component expectation

Write \(\alpha=2^{N-2}\). Fix an unordered pair \(xy\) and let \(K=G-xy\) if \(xy\) is an edge of \(G\), and \(K=G\) otherwise. Select uniformly a subset \(S\) containing \(x,y\). This is the same as fixing the two endpoints retained and retaining every other vertex independently with probability \(1/2\). Let \(C_x,C_y\) denote their components in \(K[S]\).

**Lemma 2.** The normalized distance for toggling \(xy\) is exactly
\[
 \frac{d(G,G\triangle xy)}{\alpha}
 =\mathbb E\left[|C_x|\,|C_y|\,\mathbf1_{\{C_x\ne C_y\}}\right].
 \tag{4}
\]

**Proof.** If either endpoint is absent, the two induced edge sets coincide. If both are present and connected already in \(K[S]\), addition changes no connectivity. If their components are distinct, adding \(xy\) joins exactly those two components, changing precisely \(|C_x||C_y|\) unordered pair queries. Deletion is the same comparison in reverse. Sum this identity over the \(\alpha\) eligible subsets. \(\square\)

All expectations below are finite uniform averages over prescribed retained/absent vertices, and all conclusions are about the original unweighted count (1).

## 3. Finite cavity estimates

### 3.1 A small typed base graph

Let \(X\) have vertices \(0,\ldots,16\). Its top vertices \(0,\ldots,7\) form an 8-cycle; its bottom vertices \(8,\ldots,15\) form another 8-cycle. For \(i=1,\ldots,7\) add the rung \(i(i+8)\); replace the rung \(0\,8\) by \(0\,16\,8\). Thus \(X\) has 17 vertices, 25 edges, degree 3 except for vertex 16, which has degree 2.

A directed cavity type \(x\to y\) represents a root of base type \(x\) whose branch through its specified neighbor \(y\) is excluded. On the 50 directed types define a nonnegative linear operator by
\[
 (Tf)(x\to y)=\frac12\sum_{z\sim_X x,\;z\ne y}f(z\to x).
 \tag{5}
\]
Let \(A\) be the rational vector whose doubled entries are given in Appendix A. Direct integer substitution verifies
\[
 A=\mathbf1+TA,\qquad 26\le A_t\le51
 \quad\text{for all directed types }t.
 \tag{6}
\]
In particular \(TA=A-\mathbf1\le(50/51)A\). We set \(\rho=50/51\), \(R=1122=22\cdot51\), and \(L=4R+4=4492\). The complete root type 16 has weighted path bound
\[
 1+\tfrac12(A_{0\to16}+A_{8\to16})=51.
 \tag{7}
\]

### 3.2 A finite clean-cavity bound

For a type \(t=x\to y\), consider the finite rooted tree of nonbacktracking base walks of length at most \(R\) starting at \(x\), with first step other than \(xy\). The root is retained; all other tree vertices are retained independently with probability \(1/2\). A tree vertex counts toward the root cluster if every vertex along its root path is retained. Let \(Z\) count these connected tree vertices at depths \(<R\); let \(F\) be the event that some connected vertex lies at depth \(R\).

**Lemma 3.** For every type \(t\),
\[
 \mathbb E[Z\,\mathbf1_{F^c}]\ge25.
 \tag{8}
\]

**Proof.** By the path count and recurrence (5), the expected connected population at depth \(k\) is \((T^k\mathbf1)_t\). Consequently
\[
 \mathbb E Z=\sum_{k=0}^{R-1}(T^k\mathbf1)_t
 =A_t-(T^RA)_t
 \ge A_t-51\rho^R.
 \tag{9}
\]
The expected frontier population is at most \(51\rho^R\), since \(\mathbf1\le A\). We bound the lost weighted population on \(F\) without any infinite-tree argument.

For each depth-\(R\) vertex \(w\), write \(F_w\) for retention of its entire root path. Conditional on \(F_w\), the path is fixed retained and all off-path vertices still have their original independent retention law. Decompose the remaining cluster by the position of the last shared vertex of its root path with the root-to-\(w\) path. At every such position, the position itself together with all admissible off-path descendants has conditional expected contribution at most the corresponding \(A\)-value: a finite depth sum is bounded by (6), and restricting branches can only decrease the sum. There are at most \(R+1\) positions, so \(\mathbb E[Z\mid F_w]\le51(R+1)\). The union bound with nonnegative \(Z\) gives
\[
 \mathbb E[Z\mathbf1_F]\le\sum_w\mathbb P(F_w)\mathbb E[Z\mid F_w]
 \le51^2(R+1)\rho^R.
 \tag{10}
\]
The elementary binomial inequality \((51/50)^{51}\ge1+51/50>2\) implies \(\rho^{1122}<2^{-22}\). Since \(51/2^{22}<1/4\) and \(51^2(1123)/2^{22}<3/4\), (9) and (10) give \(\mathbb E[Z\mathbf1_{F^c}]> A_t-1\ge25\). In particular (8) holds. \(\square\)

The proof is a finite sum over paths and common prefixes. No assumption on an infinite percolation cluster, moment convergence or limiting graph is needed.

## 4. Finite high-girth attachments

### 4.1 Construction of the cover

Use the alphabet \(\mathbb Z/25\mathbb Z\) and label a base edge \(xy\) by \(\ell(xy)=x+y\bmod25\). This label is symmetric, and at a fixed vertex the labels of distinct incident edges are distinct, because all vertex labels lie in \(0,\ldots,16\).

Let \(B\) be the set consisting of the empty word and all words of lengths \(1,\ldots,L\) in this alphabet with consecutive letters unequal. Its cardinality is \(q\) in (3). For every letter \(i\) define a permutation \(s_i\) of \(B\) as follows: if the word begins with \(i\), delete that initial letter; otherwise, if the word has length less than \(L\), prepend \(i\); otherwise fix the word. Each \(s_i\) is an involution. Every nonempty sequence of at most \(L\) letters with adjacent letters unequal acts on the empty word to produce the corresponding nonempty word in reverse order; all successive prepend operations fit within the length bound. Its permutation product is therefore not the identity.

Define \(Y\) on \(V(X)\times\operatorname{Sym}(B)\), with \((x,\pi)\) adjacent to \((y,\pi s_{\ell(xy)})\) whenever \(xy\) is an edge of \(X\). Involutions give symmetry; simplicity follows from the distinct base endpoints. Every neighbor of a base vertex lifts uniquely from each sheet, so projection to \(X\) is a graph cover.

**Lemma 4.** The cover \(Y\) is finite, simple, and has no simple cycle of length at most \(L\).

**Proof.** A simple cycle projects to a nonbacktracking closed walk: immediate reversal of the base edge would force return to the previous lifted vertex by unique lifting. Its successive edge labels are unequal, by local injectivity. If its length is at most \(L\), the permutation product is not the identity as proved above. The action by multiplication on permutation sheets is free; hence it cannot return to its starting sheet. This contradicts closure of the lifted cycle. \(\square\)

Using the entire symmetric group, rather than restricting to the generated group or a connected component, gives exactly \(17q!\) vertices and avoids any connectivity assumption.

### 4.2 Local geometric consequences

In \(Y\), every radius-\(R\) rooted neighborhood is represented without collisions by its nonbacktracking walk tree through depth \(R\). Indeed a walk collision or additional interior edge yields a simple cycle of length at most \(2R+1<L\). At a root, removing the first branch toward one specified neighbor produces the directed cavity tree of its base type.

A cavity may be used in two ways. For a lower bound on component size it is enough that the tree vertices have ordinary independent retention with root fixed; ignoring the excluded branch cannot decrease the actual cluster below the local connected population. For component confinement we also need the excluded neighbor absent or its edge removed. On \(F^c\), no retained root path reaches depth \(R\), and every edge leaving a cavity interior other than the excluded root edge stays within the tree or reaches its frontier. Thus the actual retained component within the attachment cannot escape. The bound (8) applies both ways. Conditioning on finitely many prescribed absences outside the cavity leaves its retention law unchanged. Disjoint cavities whose roots are retained and whose forced absences lie outside both have independent good-event weighted sizes.

Choose a lifted vertex \(r\) of type 16. Let \(\mu\) be the expected size of its component under retention in \(Y\) conditional on \(r\) retained. A cavity lower bound yields \(\mu\ge25\). For the upper bound, every connected vertex has a simple retained path in \(Y\) from \(r\), of length at most \(|V(Y)|-1\). Counting each such possibility by the union bound and projecting to the uniquely lifted nonbacktracking base paths gives at most (7): each path of length \(k\) contributes \(2^{-k}\), and every finite length sum in an outgoing cavity is at most \(A\). Hence
\[
 25\le\mu\le51.
 \tag{11}
\]
The upper bound counts paths, not distinct reachable vertices, so collisions cannot invalidate it.

## 5. The two-copy construction and exact core distance

Make two disjoint, identical copies \(Y_A,Y_D\) of \(Y\), and name corresponding type-16 roots \(a,d\). Add distinct singleton vertices \(b,c\). The graph \(G\) keeps all internal attachment edges and adds the path \(a-b-c-d\); \(H\) instead adds \(a-c-b-d\). The label set is unchanged. Since their core edge sets differ, \(G\ne H\).

Internal connectivity of either attachment is independent of changes to the core: a simple path cannot exit and re-enter an attachment whose only external interface is its root, without repeating the root. If a core label is retained, the only attachment component capable of interacting with the core is its root component (or the singleton itself). Conditional on a fixed retained subset of the four core labels, these components have independent sizes with mean weights
\[
 (w_a,w_b,w_c,w_d)=(\mu,1,1,\mu).
\]

**Lemma 5.** For two graphs which keep the attachments fixed and only alter core edges, their full distance divided by \(2^{N-4}\) is exactly the weighted query count on the core, in which each unordered endpoint pair \(ij\) has weight \(w_iw_j\).

**Proof.** Fix each retained core subset \(T\subseteq\{a,b,c,d\}\) and average uniformly over the \(2^{N-4}\) private retention choices. Within an attachment, query connectivity is unchanged. Across the retained root components or singletons, a connectivity difference occurs precisely when the corresponding core labels are connected in one core induced on \(T\) and not the other. Each such pair of components contributes the product of its sizes; the two sizes are independent and their expected product is \(w_iw_j\). Components detached from their root contribute no changed cross queries. Summing over \(T\) proves the identity. \(\square\)

Appendix B gives the pairwise coefficients, calculated from the 16 possible retained core subsets. The weighted distance of the two paths is \(8\mu\). Each of the six core edge toggles from \(G\) has weighted distance at least \(\mu^2+2\mu\), with equality for adding \(ac\) or \(bd\). Dividing by \(4\) converts the weighted count to the normalization \(\alpha=2^{N-2}\), giving
\[
 d(G,H)/\alpha=2\mu\le102,\qquad
 d(G,G\triangle xy)/\alpha\ge(\mu^2+2\mu)/4>2\mu
 \tag{12}
\]
for all core pairs \(xy\), since \(\mu\ge25>6\). This is a lifting identity to ordinary unweighted graphs, not a relaxation of the problem.

## 6. Every noncore toggle

We apply (4), always with the two toggle endpoints retained. Only lower bounds on the sizes inside attachments are needed; outside vertices can increase those sizes but cannot reconnect two components separated within the same attachment, since all outside connections go through its unique root.

**Case A: deletion within one attachment.** Suppose \(xy\) is an existing attachment edge. In the graph with that edge removed, take the depth-\(R\) cavities at \(x,y\) excluding the branches toward each other. They are disjoint: an intersection would yield an alternative path between \(x,y\) of length at most \(2R\) and thus a cycle of length at most \(2R+1\) with the removed edge. Each good event confines the retained part of the respective component within the attachment to its cavity. On their intersection the components are distinct, and the two good-event sizes are independent. Equations (4) and (8) give a normalized lower bound \(25^2=625>102\).

**Case B: addition within one attachment.** Let \(xy\) be a nonedge. If \(k=\operatorname{dist}_Y(x,y)\) is finite and \(2\le k\le2R+1\), fix a shortest path \(P\) between them and force its first and last interior vertices absent (one forced absence if \(k=2\), two otherwise). This event has probability at least \(1/4\). Take the cavities from \(x\) and \(y\) excluding their first edges along \(P\). Each cavity avoids \(P\) except at its root: a first return to \(P\) would form a cycle of length at most \(R+k\le3R+1\). An intersection of the cavities would produce a path between \(x,y\) disjoint from the interior of \(P\), of length at most \(2R\), and hence a cycle of length at most \(2R+k\le4R+1\). Both are impossible. In particular the forced vertices lie outside both cavities.

If \(k>2R+1\) or the endpoints lie in different components of the attachment, choose an arbitrary neighbor of each endpoint and force both absent. The radius-\(R\) balls are disjoint and neither chosen neighbor lies in the opposite ball; the excluded branches ensure these absences are outside the relevant cavities as well. The probability is at least \(1/4\). In either distance case we have conditional independence and confinement of the retained components within the attachment on both good events. Therefore the normalized bound is \(625/4=156.25>102\). The case of distinct components is included and requires no connectivity assumption.

**Case C: addition between distinct attachments.** Force \(b\) absent, with probability \(1/2\). Then the two attachments cannot communicate via the core path in \(G\), so the components of the two retained endpoints remain distinct. Each has mean size at least 25 by an ordinary cavity lower bound, independently of the other. Thus the normalized distance is at least \(625/2=312.5>102\). This also covers cross-attachment endpoints that are roots, although pairs already counted as core pairs may be left to (12).

**Case D: addition between a core singleton and a private attachment vertex.** By reflection of the construction it suffices to consider \(b\) and a vertex \(x\) other than the root of its attachment.

* If \(x\in Y_A\setminus\{a\}\), force \(a\) absent and \(c,d\) retained. Conditional on \(b,x\) retained this event has probability \(1/8\); it separates \(x\) from \(b\), while \(b\) reaches the retained root component in \(Y_D\), of mean size \(\mu\). In \(Y_A-a\), the expected component size of the retained \(x\) is at least 25: when \(a\) is at distance at most \(R\), exclude the branch along a shortest \(x\)-to-\(a\) path, so the high girth prevents \(a\) from entering the cavity; otherwise any cavity avoids \(a\). For this size-only bound the excluded neighbor need not be absent. The conditional attachment sizes are independent. Equation (4) gives a normalized bound \(25\mu/8>2\mu\).
* If \(x\in Y_D\setminus\{d\}\), force \(c\) absent and \(a\) retained. This event has probability \(1/4\) and keeps \(x\) separated from \(b\), while \(b\) reaches the retained component of \(a\). The size lower bound for \(x\) is 25, independently of \(Y_A\); hence the normalized bound is \(25\mu/4>2\mu\).

The existing edges of \(G\) are precisely the internal attachment edges and three core edges. Every pair of distinct vertices belongs to the core-pair case or one of A–D. The bounds prove strict inequality (2) after multiplication by the positive factor \(\alpha\). The vertex count (3) follows from the two full covers and two singletons. This proves Theorem 1. \(\square\)

## 7. Discussion

A one-edge scan has only \(\binom N2\) candidates. In the constructed input it misses the exact nearest separation distance, regardless of how these candidates are ordered or ties among them resolved. This observation alone does not determine the true minimum, the corresponding integer error tolerance, or the complexity of exact search; it does not refute the oracle-learning algorithms or other theorems of [1]. Nor does it address the Bayesian/DAG conjecture.

The two ingredients have different roles. Swapping the internal singleton positions creates a low-cost alternative in a weighted four-label calculation, while sufficiently large finite attachment cavity populations penalize all single-edge modifications, including those not involved in the swap. High girth only serves to supply the finite local independence and disjointness certificates; an explicit finite cover discharges that condition. The witness is extremely large, and finding a much smaller witness, or classifying inputs with the one-edge attainment property, remains natural. Suggestions of overlooked related work are welcome.

## Appendix A. Exact directed-type coefficient table

For the base top vertex \(i\) and the corresponding bottom vertex, the columns give \(2A\) for the excluded previous cycle neighbor, next cycle neighbor, and rung neighbor respectively. At \(i=0\) the rung neighbor is vertex 16; the two directed types rooted at 16 both have \(2A=52\).

| \(i\) | previous | next | rung |
|---:|---:|---:|---:|
| 0 | 77 | 77 | 100 |
| 1 | 98 | 86 | 91 |
| 2 | 101 | 93 | 96 |
| 3 | 102 | 98 | 99 |
| 4 | 101 | 101 | 100 |
| 5 | 98 | 102 | 99 |
| 6 | 93 | 101 | 96 |
| 7 | 86 | 98 | 91 |

Let \(D=2A\). The verification for every type is the integer equality \(2D_{x\to y}=4+\sum_{z\sim x,\;z\ne y}D_{z\to x}\). For example, \(x=16,y=0\) gives \(104=4+100\), and \(x=0,y=16\) gives \(200=4+98+98\); the remaining types are directly checked by the table, including the duplicated top/bottom values. Its minimum is 52, its maximum is 102; (6) follows on dividing by two. The arithmetic constants in Lemma 3 can be checked without floating point using \(51\cdot4<2^{22}\) and \(4\cdot51^2\cdot1123<3\cdot2^{22}\).

## Appendix B. Exact core coefficients

The core base path is \(a-b-c-d\). For each unordered endpoint pair, only the four core retained sets containing that pair contribute. For a comparison graph \(J\), the coefficient is the sum of the four binary disagreements of connectivity in those induced core graphs. This yields:

| \(J\) | \(ab\) | \(ac\) | \(ad\) | \(bc\) | \(bd\) | \(cd\) |
|:---|---:|---:|---:|---:|---:|---:|
| swap to \(a-c-b-d\) | 2 | 2 | 0 | 0 | 2 | 2 |
| toggle \(ab\) | 4 | 2 | 1 | 0 | 0 | 0 |
| toggle \(ac\) | 0 | 2 | 1 | 0 | 0 | 0 |
| toggle \(ad\) | 0 | 1 | 3 | 0 | 1 | 0 |
| toggle \(bc\) | 0 | 2 | 1 | 4 | 2 | 0 |
| toggle \(bd\) | 0 | 0 | 1 | 0 | 2 | 0 |
| toggle \(cd\) | 0 | 0 | 1 | 0 | 2 | 4 |

With weights \((\mu,1,1,\mu)\) the pair products are \((\mu,\mu,\mu^2,1,\mu,\mu)\); the table therefore gives swap cost \(8\mu\) and toggle costs, in row order, \(\mu^2+6\mu,\ \mu^2+2\mu,\ 3\mu^2+2\mu,\ \mu^2+4\mu+4,\ \mu^2+2\mu,\ \mu^2+6\mu\). For instance, the \(ac\) addition changes the \(ac\) connectivity whenever \(b\) is absent and changes \(ad\) only when \(b\) is absent and \(c\) present; all other pair counts are zero. Every table entry can similarly be inspected using the four retained subsets that contain its pair.

## Appendix C. Lean verification, research provenance and availability

The source-facing formal results are named `Q810.Counterexample.strict_counterexample : StrictCounterexampleGoal` and `Q810.Counterexample.original_conjecture_one_false : RefutedSourceGoal`. They use the ordinary `Q810.distance`, `Q810.edgeToggle` and existing `Q810.ModularChallenge.SourceNearest` and the exact bridge from a one-edge change to a toggle. In particular the terminal proposition quantifies existentially over label sets of finite size at least two and asserts distinct finite simple graphs with a strict inequality against every toggle, including all noncore pairs; it does not itself assert the explicit numerical size in (3).

The terminal compilation completed successfully with 39 accepted native positive source/object module pairs; three mutually disjoint official axiom report lists comprise 117, 236 and 120 distinct declarations, respectively (473 total), with only the standard Lean axioms or their subsets, no `sorryAx`. Both terminal statements report `propext`, `Classical.choice` and `Quot.sound`. Three literal-false negative controls were rejected and emitted no object output. Independent semantic review and the case-specific retrospective admission review have passed; local research registration and the consumer readback are complete. This does not constitute general machine source-map certification, independent third-party replay, or journal peer review. The [immutable public source terminal](https://github.com/zycxfyh/math-public/blob/2b24d8f3286e3196605d037811de827fa369fed6/lean/q810-separation-query/Q810CounterexampleTerminal.lean) and [versioned evidence directory](https://github.com/zycxfyh/math-public/tree/2b24d8f3286e3196605d037811de827fa369fed6/lean/q810-separation-query/append-only-original-counterexample) are published at merged commit `2b24d8f3286e3196605d037811de827fa369fed6`. The [official cold Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53304576814/job/165078039635) compiled 63 project modules and checked 457 fresh ordinary declaration names, defining modules and axiom sets; 255 historical declarations were unchanged, not re-audited. The [final official Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53305907438/job/165082326024) reused 63 modules with zero compilation, checked the same fresh 457 and accepted the 64,634,863-byte export with the default kernel checker. The 16 remaining declarations of the 473 local native audits are separate native kernel-internal evidence, not direct ordinary Linux replay. The toolchain pins are Lean 4.38.0-rc2 and Mathlib `b7808c32e98265187e4a9da8ff7380cebbf94efc`. The accepted proof scope and counts are unchanged by this manuscript publication. The public provenance JSON records the exact CI run identifiers and digests, including the distinct reviewed and current-view historical Stage 1–6 log hashes. The historical scoped public manuscript remains a distinct result in [4].

**Contribution and AI disclosure.** Zihan Xi selected and prioritized the research problem, designed the full-Lean and counterexample-oriented validation workflow, coordinated research and review, and directed disclosure and attribution. AI systems assisted with literature research, mathematical exploration and proof construction, Lean formalization, adversarial review, and manuscript preparation. The present contribution is the finite strict unweighted counterexample to Conjecture 1 and its verified source-facing formal theorem; precise prior results above are credited at their own scope. This is an AI-assisted research draft; journal peer review has not been completed.

## References

[1] J. Harviainen, P. Parviainen, and V. S. Sharma. *Learning Bayesian and Markov Networks with an Unreliable Oracle*. Proceedings of the 42nd Conference on Uncertainty in Artificial Intelligence, PMLR 337:2059–2074, 2026. See §§2 and 3.2, Conjecture 1 (p. 2065). https://proceedings.mlr.press/v337/harviainen26a.html ; preprint arXiv:2603.09563v1, https://arxiv.org/html/2603.09563v1 .

[2] 10m-u, *Open problems from doctoral theses and recent papers*, entry Q810 (catalog snapshot at commit ca8d4d44ba3db527f19f28928c240168f545ecfe). https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/problems/statistics_data_science/experimental-design-causal-inference.md#q810-is-the-nearest-undirected-dependence-model-one-edge-away

[3] 10m-u, external research packet, *A focused research portfolio for the Bayesian knowledge system*, §4 (Q810), 5 October 2026. Reported partial result and finite evidence; catalog notes it was not independently re-derived there. https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/packet-2026-10-05/bks_research_results.md

[4] Z. Xi. *A one-edge nearest neighbour in separation distance for recursively decomposable graphs*. AI-assisted Math Public research manuscript, version 0.1, 2 January 2027. Historical Stage 1–6 scoped result, requiring a supplied finite-depth recursive join/union decomposition for the native theorem. Immutable [edition record](https://github.com/zycxfyh/math-public/blob/cf75ea64ad12555bdef9e5b86f3380fafc71c9a8/preprints/q810-separation-query/v0.1/VERSION.md) and [PDF](https://github.com/zycxfyh/math-public/blob/cf75ea64ad12555bdef9e5b86f3380fafc71c9a8/preprints/q810-separation-query/v0.1/paper.pdf); [manuscript landing page](https://github.com/zycxfyh/math-public/blob/cf75ea64ad12555bdef9e5b86f3380fafc71c9a8/preprints/q810-separation-query/README.md). The historical proof is preserved at https://github.com/zycxfyh/math-public/tree/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query .

[5] DannyExperiments. *A four-vertex counterexample for one-arc Bayesian network neighbors*, version 1.0.0. Fixed-input DAG interpretation of Conjecture 2; its class-level question with free reorientation is outside that counterexample. https://github.com/DannyExperiments/four-vertex-one-arc-neighbors ; version-specific release: https://github.com/DannyExperiments/four-vertex-one-arc-neighbors/releases/tag/v1.0.0 ; the repository links version DOI https://doi.org/10.5281/zenodo.24572566 .
