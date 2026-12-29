#set page(paper: "us-letter", margin: (x: 1.2in,y: .9in), numbering: "1")
#set text(font: "New Computer Modern",size: 11pt)
#set par(justify: true,leading: .54em)
#align(center)[#text(size:15pt,weight:"bold")[Exact squared $ell_2$ balanced-partition extrema for finite bipartite graphs]

29 December 2026, version 0.2]

*Abstract.* For balanced tripartitions of finite bipartite graphs with part size $m$, we give an exact closed formula for the maximum minimum squared internal-edge norm. For $m=2u$ the value is $u^4$; for $m=2u+1$ it is $u^2(u+1)^2$ up to $u=10$, and $u^2(u+1)^2-4(u-1)$ thereafter. We classify its extremizers for every positive order and show that four or more parts strictly improve the three-part maximum exactly when $m=6$ or $m>=8$. At any positive extremum a bipartite graph must be complete bipartite. For arbitrary positive part count $k$ and $m$, our earlier one-exception profile reduces the exact squared minimum at fixed shore size to at most $2(floor(m/2)+2)$ integer candidates, giving an exact $O(k m^2)$ arithmetic-operation algorithm over all shores. All these results are verified in Lean. The setting is the bipartite subproblem of balanced $ell_2$ partitions of triangle-free graphs.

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
case $a = k m$ has no remaining quotas and is already separated.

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
optimum exactly $C_(k,m)$.

]
Each oriented list requires at most $floor(m\/2) + 1$ trials
and an optional pure value. Thus the combined list has length at most
$2\(floor(m\/2) + 2\)$. Each trial requires a bounded number of
integer arithmetic operations and comparisons, independent of $k$.
Scanning the $k m + 1$ shore counts yields an $O\(k m^2\)$
arithmetic-operation algorithm. This is a count of arithmetic
operations, not a bit-complexity or measured runtime bound.

= Closed tripartition values and extremizers
<closed-tripartition-values-and-extremizers>
Write $B_k\(m\)= C_(k,m)$ for the squared extremum from
Theorem 2\; thus its square root is the norm extremum. The
following formulas supplement the arbitrary-part algorithm with exact
structural results.

#block[
*Theorem 3 (Closed tripartition values and extremizers).* For every positive $m$,
$ B_3(m)= cases(u^4 & m=2u, u^2(u+1)^2 & m=2u+1 upright(" and ") 0<=u<=10, u^2(u+1)^2-4(u-1) & m=2u+1 upright(" and ") u>=11) $
For $m gt.eq 2$ a bipartite graph of order $3 m$ is an extremizer if and
only if it is complete bipartite and its ordered first-shore size
belongs to the following list: #align(center)[#table(columns:3,align:center,inset:(x:5pt,y:3pt),stroke:none,[$m$],[$u$],[Shore sizes],[$2u$],[1, 2],[$u$, $3u$, $5u$],[$2u$],[$u>=3$],[$3u$],[$2u+1$],[1],[1, 2, 4, 5, 7, 8],[$2u+1$],[2--10],[$u+1$, $5u+2$],[$2u+1$],[$u>=11$],[$3u+1$, $3u+2$])] For $m = 1$ every graph has zero
objective. In the list the two shore orders need not represent different
unlabelled graphs.

]
#block[
#emph[Proof.] A pure-plus-one allocation always bounds a shore minimum
above by $f_m\(a med mod med m\)$. We use the normalization of
Theorem 1 in both shore orientations.

For $m = 2 u$, this bound is at most $u^4$, strictly below it unless the
residual is $u$. At shore size $3 u$ both orientations have one full
quota and two remaining quotas $x + y = u$. The identity
$ f_(2 u)\(x\)+ f_(2 u)\(y\)= u^4 + 2\(x y\)^2 $ establishes the minimum
$u^4$, attained with a zero quota.

For $u gt.eq 3$ the approximately equal three-way split of
$u = 3 v + s$, with $s = 0,1,2$, $v gt.eq 1$, has deficit from $u^4$
given respectively by
$ 6 v^4, #h(1em) 6 v^4 + 8 v^3, #h(1em) 6 v^4 + 16 v^3 + 12 v^2 - 2 . $ All
are positive. Thus the outer critical shores $u,5 u$ cannot maximize,
since one orientation admits this split. The two exceptional even sizes
are covered below.

Now let $m = 2 u + 1$, $u gt.eq 11$, and put $H = f_m\(u\)- 4\(u - 1\)$.
Outside the two critical residuals $u,u + 1$ the pure witness is
strictly below $H$: the integer product $x\(m - x\)$ is at most
$u\(u + 1\)- 2$ there. At the central shore $3 u + 1$ the normalized
allocations have one full quota and two low quotas summing to $u$ or
$u + 1$, according to orientation. For $x + y = u$,
$ f_m\(x\)+ f_m\(y\)- f_m\(u\)= 2 x y\(x y - u - 1\). $ If $x y = 0$,
the lower bound $H$ is immediate. Otherwise $\(x - 1\)\(y - 1\)gt.eq 0$
gives $x y gt.eq u - 1$, and the gap from $H$ factors as
$2\(x y - u + 1\)\(x y - 2\)gt.eq 0$. The pair $\(1,u - 1\)$ attains
$H$. For $x + y = u + 1$ the difference from $f_m\(u\)$ equals
$2 x y\(x y + u\)gt.eq 0$. Hence the central shore and its complement
have exact minimum $H$.

At a critical residual, two available low bins of total mass $u$ suffice
to attain $H$. If they are unavailable in that orientation, the
complementary orientation admits three low bins of total mass $u + 1$,
for tripartition. The balanced triple of $u + 1 = 3 v + s$, where
$v gt.eq 4$, has deficits from $H$, on writing $t = v - 4 gt.eq 0$,
given by #align(center)[#table(columns:2,align:center,inset:(x:5pt,y:3pt),stroke:none,[$s$],[Deficit],[0],[$6t^4+72t^3+294t^2+420t+56$],[1],[$6t^4+80t^3+366t^2+612t+180$],[2],[$6t^4+88t^3+450t^2+880t+412$])] Each is strictly positive.
Reducing one positive quota by one gives a feasible three-way split for
mass $u$ with no greater cost, since the split is in the low half. Thus
any outer critical shore admits a strict improvement in at least one
orientation, leaving just the two central shore sizes.

For completeness the following finite arithmetic table checks the
remaining cases directly from the proven candidate list
the candidate-score formula. It gives the maximum and the entire
maximizing shore list, in the indicated finite residue ranges:
#align(center)[#table(columns:3,align:center,inset:(x:5pt,y:3pt),stroke:none,[$m$],[$B_3(m)$],[Shore sizes],[2, 4],[$u^4$],[$u$, $3u$, $5u$],[1],[0],[0, 1, 2, 3],[3],[4],[1, 2, 4, 5, 7, 8],[$2u+1$ ($2<=u<=10$)],[$f_m(u)$],[$u+1$, $5u+2$])] These
finite statements are evaluated by ordinary kernel decision on the
min--max list, rather than by an assumption about all graph partitions.

Finally, a positive extremum forces completeness, by the following
argument (which in fact applies for all $k$). For a bipartite graph
$G subset.eq G_a$, take an optimal balanced partition of $G_a$ with
positive score. Some part contains vertices in both shores. If $G$ omits
a cross edge, permute the two shores independently so its endpoints lie
in this mixed part. The quotas and complete-graph cost remain unchanged,
but the corresponding induced edge count in that part is strictly
smaller in $G$. All other actual counts are no greater than those of
$G_a$. Squaring the nonnegative counts strictly reduces the sum. Thus no
proper spanning subgraph of a maximizing complete bipartite graph can
attain a positive maximum. The zero case $m = 1$ is excluded from this
assertion.

]
= The gap for four or more parts
<the-gap-for-four-or-more-parts>
#block[
*Theorem 4 (Part-number gap).* At fixed positive $m$, $B_ell\(m\)lt.eq B_k\(m\)$ whenever
$1 lt.eq k lt.eq ell$. For every $k gt.eq 4$,
$ B_k\(m\)< B_3\(m\) & arrow.l.r.double m = 6 med upright("or") med m gt.eq 8,\
B_k\(m\)= B_3\(m\) & arrow.l.r.double m lt.eq 5 med upright("or") med m = 7 . $

]
#block[
#emph[Proof.] The monotonicity follows by reserving a pure part of size
$m$ on a shore of a complete bipartite graph on $\(k + 1\)m$ vertices,
and optimizing the remaining $k m$ vertices. Such a shore always exists
for $k gt.eq 1$. It is enough for strictness to treat four parts.

At a nonzero residual $b$ the low-bin capacities of the two
complementary orientations sum to $k + 1$: if $a = r m + b$, the
complement is $\(k - r - 1\)m +\(m - b\)$. For $k gt.eq 4$ one
orientation has at least three available bins. If $m = 2 u gt.eq 6$,
only the critical residual $u$ needs consideration; its three-way split
above gives strictness. For odd $m = 2 u + 1 gt.eq 23$, noncritical
residuals already give a strict pure bound, while critical residuals are
$u,u + 1$\; three bins in at least one orientation give the strictly
smaller balanced-triple score from the preceding proof. For odd
$m = 9,11,dots.h,21$, direct evaluation of the exact four-part
formula gives $f_m\(u\)- 4\(u - 1\)$, strictly less than
$B_3\(m\)= f_m\(u\)$. These are seven finite evaluations of the proven
formula.

For the remaining part sizes (except $m = 1$), the following small-shore
lower certificates work for arbitrary $k gt.eq 3$:
#block(breakable:false)[#align(center)[#table(columns:6,align:center,inset:(x:5pt,y:3pt),stroke:none,[$m$],[2],[3],[4],[5],[7],[$a$],[1],[2],[2],[3],[4],[$w$],[1],[4],[8],[16],[36])]] For each column $f_m\(x\)gt.eq w x$ throughout
the integer low half, and $w a gt.eq B_3\(m\)$. In the orientation with
shore size $a < m$, every low candidate therefore has score at least
$B_3\(m\)$. In the complementary orientation the normalized full quotas
leave a sole residual of $m - a$, and $f_m\(m - a\)gt.eq B_3\(m\)$.
Consequently the minimum of the feasible candidates is at least
$B_3\(m\)$, attaining equality by monotonicity. For $m = 1$ all parts
are singletons and all scores are zero. The cases exhaust the positive
integers.

]
The native terminal statements
`SparsePartition.tripartition_closed_maximum` and
`tripartition_extremizer_iff` use the literal induced unordered edge
cardinalities of finite simple graphs on the two shores. The general
positive-score completeness statement is `extremizer_complete`, and
`fourplus_gap_exact` compares exact finite maxima with no upper bound on
$k$ or $m$. Eleven additional Lean modules preserve all nine original
modules. An independent import checks 37 standard/subset axiom reports,
including the actual $K_(9,9)$ graph with one missing edge, the
transition at $m = 21,23$, and the excluded outer shore and attained
central shores at $m = 23$. Neither the new closed formula nor the gap
depends on the corroborating dynamic program.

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

The original nine Lean modules were compiled, including a fresh import audit with
34 standard/subset axiom reports. The concrete controls above,
infeasible mass, pure quotas, and one-part quota behavior are checked by
ordinary kernel decision. An additional independent exact integer
dynamic-program comparison found agreement in 16,980 rows for
$1 lt.eq k lt.eq 8$, $1 lt.eq m lt.eq 30$ and every feasible shore
count. That computation corroborates the formula but is not used to
prove either theorem. The combined native proof has twenty research modules. The result is for bipartite graphs, not arbitrary
triangle-free graphs, and does not determine the general-exponent
problem. #emph[Proof artifact.]
#link("https://github.com/zycxfyh/math-public/tree/d2ed2fba060a7f7b44e75525e939a94a482a6cdc/lean/p065-bipartite-profile")[Immutable Lean source and replay instructions.]

#bibliography("references.bib")
