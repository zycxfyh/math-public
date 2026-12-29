#set page(paper: "us-letter", margin: (x: 1.2in,y: .9in), numbering: "1")
#set text(font: "New Computer Modern",size: 11pt)
#set par(justify: true,leading: .54em)
#align(center)[#text(size:15pt,weight:"bold")[Exact squared $ell_2$ balanced-partition extrema for finite bipartite graphs]

29 December 2026, version 0.1]

*Abstract.* For every pair of positive integers $k,m$, we determine the maximum, over bipartite graphs of order $k m$, of the minimum sum of squares of the internal edge counts in a balanced $k$-partition. A complete bipartite graph with shore size $a$ reduces to an integer allocation with cost $x^2(m-x)^2$ per part. We show that, after exchanging shores if necessary, an optimal allocation has as many pure full quotas as possible, one exceptional quota and remaining low quotas differing by at most one. Its minimum is therefore determined by a list of at most $2(floor(m/2)+2)$ integer candidates. Taking the maximum over shore sizes gives an exact algorithm with $O(k m^2)$ arithmetic operations, valid at all finite orders. The allocation theorem, executable formula and sharp upper and lower graph statements are verified in Lean. This determines the bipartite subproblem of the balanced $ell_2$ question in triangle-free graphs.

= The bipartite profile
<the-bipartite-profile>
For integers $k,m > 0$ and a finite simple graph $G$ on $k m$ vertices,
define the squared balanced objective
$ M_(k,m)\(G\)= min_(V\(G\)= V_1 dot(union) dots.h.c dot(union) V_k\
\|V_i\|= m) sum_(i = 1)^k e_G\(V_i\)^2, $ where $e_G\(V_i\)$ denotes
the number of edges induced by $V_i$. Its square root is the balanced
$ell_2$ quantity $D_(k,2)^b\(G\)$ in the notation of Li, Li, Wang and
Wang #cite(<llww>), whose Problem 1.5 asks for the corresponding maximum over
triangle-free graphs for sufficiently large order and also other
exponents. They establish the infinity-norm result and a reduction to
their complete bipartite quantity for sufficiently large fixed
exponents. For bisections, Wu #cite(<wu>) gives the sufficiently-large
triangle-free upper bound for $1 lt.eq p lt.eq 2$ and, again for
sufficiently large even order, exact extremal values and graphs for each
fixed $p > 2$. Here we use an integer exchange argument to address
arbitrary $k$, finite order, and the bipartite class at $p = 2$.

Write $G_a = K_(a,k m - a)$, with $0 lt.eq a lt.eq k m$, and
$ f_m\(x\)= x^2\(m - x\)^2 . $ If a part contains $x$ vertices of the
first shore, its internal edge count is $x\(m - x\)$. Thus
$ M_(k,m)\(G_a\)= min {sum_(i = 1)^k f_m \( x_i \) : x_i in bb(Z) , med 0 lt.eq x_i lt.eq m , sum_(i = 1)^k x_i = a} . #h(1em) "(1)" $
Conversely each such quota allocation is realized by partitioning the
first shore into sets of sizes $x_i$ and the other into sets of sizes
$m - x_i$. There is no relaxation or rounding error in
(1).

#block[
*Theorem 1 (One-exception profile).* For $0 lt.eq a lt.eq k m$, an optimal quota allocation
exists such that, possibly after replacing every quota by its complement
$m - x_i$ and replacing $a$ by $k m - a$, the following holds. If
$a = k m$, the optimal score is zero. Otherwise let
$r = floor(a\/m) < k$. There are $r$ full quotas equal to $m$\;
all other quotas are at most $floor(m\/2)$. Among these
remaining quotas, all but at most one differ pairwise by at most one.

]
#block[
#emph[Proof.] Select among the minimizers of
(1) one maximizing the secondary sum
$sum_i x_i^2$.

First, a nonzero low mixed quota $x lt.eq m\/2$ and a nonfull high mixed
quota $y gt.eq m\/2$ cannot coexist in different positions. The
replacement $\(x,y\)mapsto\(x - 1,y + 1\)$ preserves feasibility and
strictly decreases both costs: $x\(m - x\)$ strictly increases on the
integer low half, and strictly decreases on the integer high half as
moved outward. Thus all mixed quotas lie in a common half, allowing a
midpoint, and we may complement the allocation if necessary.
Complementation leaves each cost unchanged and changes the secondary sum
by the constant $k m^2 - 2 m a$, so it preserves the tie-breaking
criterion.

In this orientation let $r$ be the number of full quotas and $b$ the sum
of the remaining (low) quotas. If $b gt.eq m$, choose one positive low
quota $x$ and increase it to $m$, reducing others by a total of $m - x$.
This is possible because the other low quotas sum to at least $m - x$:
trim them successively until that amount has been removed. Each trimmed
quota stays in the low half and cannot increase its cost, while the
chosen quota changes a positive cost to zero. This contradicts
optimality. Therefore $b < m$ and $r = floor(a\/m)$.

It remains to study the low quotas. With forward difference
$D\(x\)= f_m\(x + 1\)- f_m\(x\)$, direct expansion gives
$ D\(x\)- D\(x - 1\)= 2 #scale(x: 120%, y: 120%)[$\($] m^2 + 1 - 6 x\(m - x\)#scale(x: 120%, y: 120%)[$\)$] . #h(1em) "(2)" $
For integer $x$ between 1 and $floor(m\/2)$, the right side
strictly decreases as $x$ increases. Call a low quota central if this
second difference is nonpositive, and call the remaining low quotas tail
quotas, including zero. The central positions form a terminal interval
of the low integer range.

Suppose two quotas $x gt.eq y$ both belong to that central interval.
Both are positive and strictly below $m$, so the outward exchange
$\(x,y\)mapsto\(x + 1,y - 1\)$ is feasible. Its change in cost is
$ D\(x\)- D\(y - 1\)= sum_(j = y)^x #scale(x: 120%, y: 120%)[$\($] D\(j\)- D\(j - 1\)#scale(x: 120%, y: 120%)[$\)$] lt.eq 0 $
by (2). Strict decrease contradicts
minimality, while equality increases the secondary sum by
$2\(x - y\)+ 2 > 0$, also impossible. Consequently there is at most one
central quota.

If two tail quotas satisfy $x gt.eq y + 2$, move one unit from $x$ to
$y$. The cost change equals
$ D\(y\)- D\(x - 1\)= - sum_(j = y + 1)^(x - 1) #scale(x: 120%, y: 120%)[$\($] D\(j\)- D\(j - 1\)#scale(x: 120%, y: 120%)[$\)$] < 0, $
because the entire intermediate interval has strictly positive second
differences. This is again impossible. All tail quotas thus differ
pairwise by at most one. Choosing the central quota as exceptional, or
any one remaining quota if there is none, proves the theorem. The pure
case $a = k m$ has no remaining quotas and is already separated.~◻

]
= An exact finite candidate list
<an-exact-finite-candidate-list>
Let $k,m > 0$. For an oriented shore count $a < k m$, put
$ r = floor(a\/m),quad b = a - r m,quad t = k - r - 1 . $ For
every integer $z$ with $0 lt.eq 2 z lt.eq m$ and $z lt.eq b$, choose the
exception $z$. If $t > 0$ write
$ b - z = t d + e,#h(2em) d = ⌊frac(b - z, t)⌋,quad 0 lt.eq e < t . $
If $t = 0$, take $d = e = 0$ and require $b = z$. In both cases require
$ 2 d lt.eq m,q q u a d e > 0 med arrow.r.double med 2\(d + 1\)lt.eq m . $
The candidate allocation comprises $r$ full quotas, one $z$, then
$t - e$ copies of $d$ and $e$ copies of $d + 1$. Its score is
$ f_m\(z\)+\(t - e\)f_m\(d\)+ e f_m\(d + 1\). #h(1em) "(3)" $ Every
retained allocation has mass $a$ and exactly $k$ quotas, all feasible.
Let $L_(k,m)\(a\)$ be the list of these scores, with the pure case
$a = k m$ represented by the list $\[0\]$.

#block[
*Theorem 2 (Exact bipartite extremum).* For all positive $k,m$ define
$ H_(k,m)\(a\)= min #scale(x: 120%, y: 120%)[$\($] L_(k,m)\(a\)union L_(k,m)\(k m - a\)#scale(x: 120%, y: 120%)[$\)$],#h(2em) C_(k,m) = max_(0 lt.eq a lt.eq k m) H_(k,m)\(a\). $
Then $H_(k,m)\(a\)= M_(k,m)\(K_(a,k m - a)\)$ for every feasible $a$,
and $C_(k,m)$ is exactly the maximum of $M_(k,m)\(G\)$ over all
bipartite graphs of order $k m$. The associated norm, rather than its
square, has maximum $sqrt(C_(k,m))$.

]
#block[
#emph[Proof.] Theorem 1 supplies an optimal quota allocation
in one of the two orientations. Every tail quota other than the
exceptional one is equal to either $d$ or $d + 1$\; mass conservation
determines their multiplicities by the quotient and remainder. It
therefore appears among the listed scores. Conversely each score is
realized by an actual allocation in the indicated orientation, and
complementing returns an allocation for the original shore count with
the same score. Thus the minimum of the list is the exact graph minimum
by (1). In particular for feasible shore
counts the combined list is nonempty.

If $G$ is bipartite with shore sizes $a,k m - a$, then it is a spanning
subgraph of $G_a$. For every balanced partition each induced-edge count
is no greater in $G$ than in $G_a$, so the same holds for their squared
sum. Taking an optimal partition of $G_a$ gives
$M_(k,m)\(G\)lt.eq H_(k,m)\(a\)lt.eq C_(k,m)$. A shore count
maximizing the finite list yields a complete bipartite graph with
optimum exactly $C_(k,m)$.~◻

]
Each oriented list requires at most $floor(m\/2) + 1$ trials
and an optional pure value. Thus the combined list has length at most
$2\(floor(m\/2) + 2\)$. Each trial requires a bounded number of
integer arithmetic operations and comparisons, independent of $k$.
Scanning the $k m + 1$ shore counts yields an $O\(k m^2\)$
arithmetic-operation algorithm. This is a count of arithmetic
operations, not a bit-complexity or measured runtime bound.

= Exact controls and formal scope
<exact-controls-and-formal-scope>
For example the complete bipartite graph $K_(4,14)$ has $k = 2,m = 9$.
Placing all four vertices of the smaller shore together gives score 400;
splitting them equally gives 392. The asymmetric allocation $\(1,3\)$
gives $8^2 + 18^2 = 388$, the exact minimum. Thus restricting the
candidates to either an all-in-one or an equal-split pattern is not
correct even in a bisection. The native computation also gives:


#align(center)[#table(columns:3,align:center,inset:(x:12pt,y:3pt),stroke:none,[$k$],[$m$],[$C_(k,m)$],[3],[6],[81],[4],[6],[75],[5],[12],[1200],[7],[10],[499])]

The actual native graph proof represents a balanced partition by a
function to $upright(F i n) thin k$ with all fibers of cardinality $m$.
The induced edge sets in the complete bipartite graph are in bijection
with pairs of chosen opposite-shore vertices, with the unordered edges
represented in Mathlib. The converse allocation construction uses finite
fiber equivalences, and edge-set inclusion proves the monotonicity for
spanning subgraphs. The terminal
`SparsePartition.original_bipartite_maximum` quantifies over every
feasible shore count and every native spanning subgraph of the
corresponding complete bipartite graph, and supplies an actual
maximizing complete bipartite graph. The exact minimum for each shore
count is `native_minimum`\; the native candidate length bound is
`linear_candidate_bound`. The executable `minimumValue` explicitly
rejects infeasible shore counts, rather than depending on truncated
natural-number subtraction.

All nine Lean modules were compiled, including a fresh import audit with
34 standard/subset axiom reports. The concrete controls above,
infeasible mass, pure quotas, and one-part quota behavior are checked by
ordinary kernel decision. An additional independent exact integer
dynamic-program comparison found agreement in 16,980 rows for
$1 lt.eq k lt.eq 8$, $1 lt.eq m lt.eq 30$ and every feasible shore
count. That computation corroborates the formula but is not used to
prove either theorem. The result is for bipartite graphs, not arbitrary
triangle-free graphs, and does not determine the general-exponent
problem. #emph[Proof artifact.]
#link("https://github.com/zycxfyh/math-public/tree/a03742ad30f4f682c5c1b7651011da9a4743e969/lean/p065-bipartite-profile")[Immutable Lean source and replay instructions.]

#bibliography("references.bib")
