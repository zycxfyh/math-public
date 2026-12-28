#set page(paper:"a4",margin:(x:24mm,y:20mm), numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.")
#align(center)[#text(size:19pt,weight:"bold")[Exact connectivity and total clique isolation in heterogeneous constituent graphs]

#text(size:9pt)[29 December 2026 · Version 0.3]]
*Abstract.* We compute total clique isolation and both vertex and edge connectivity of constituent graphs with a complete core, private cliques and interfaces of variable sizes. Four cuts determine the exact edge connectivity. For $q>=2$, $r>=2$ and required edge threshold $ell>=2r-2$, we give the exact family minimum order $q(ell+1)+max(T_*,2q,r)$, where $T_*$ is a least balanced connector total. We also solve the local support/private optimization for every threshold, prove a many-block minimum formula when $q>=ell+1$, and give a gated extension to smaller $q$. At fixed feasible connector total, balanced allocations are optimal for thresholds 2 and 3, but fail at threshold 4: for two blocks with private sizes at least four and six total connectors the unrestricted least order is 17 versus balanced 18; the global minimum over connector totals is 16. All these graph-family results are verified in Lean.

*Keywords:* total clique isolation, edge connectivity, vertex connectivity, constituent graphs.

= Introduction
<introduction>
For a finite simple graph $G$ and positive integer $r$, a set
$D subset.eq V\(G\)$ is a total $r$-clique isolating set if every vertex
of $D$ has a neighbor in $D$ and the graph induced outside the closed
neighborhood $N_G\[D\]$ contains no $r$-clique. Its minimum possible
size is $iota_t(G,r)$. Cao, An and Wu @cao established the
connected-graph upper bound $2 n\/\(r + 2\)$ when $r gt.eq 3$ and
$n gt.eq r + 2$. Xiao and Zhang @xiao, Theorem 1.2, characterize
equality through a constituent structure with a single connecting
vertex, a support vertex and a private clique. Zhang, Wang and Xu @zhang
also characterize the extremal connected graphs. The presence of bridges in these structures motivates Problem 4.2 of @xiao: find
sharp upper bounds under higher vertex and edge connectivity.

We replace the connecting and support vertices by groups of variable
sizes and keep a complete connecting core. The isolation argument
survives this enlargement, whereas the connectivity is governed by four
different cuts. Our second result shows how unequal group sizes can
strictly improve the optimal order at fixed connectivity in this family.
These results give lower-bound examples for the general extremal
problem; the universal upper bound is not addressed.

= Construction and exact invariants
<construction-and-exact-invariants>
Fix $q gt.eq 2$, $r gt.eq 1$. For each $i in {1,...,q}$, choose
three disjoint vertex sets $C_i, S_i, P_i$ of sizes
$t_i >= 1, s_i >= 1, k_i >= r$. The groups for different $i$
are disjoint. Let $C = union.big_i C_i$ form one complete graph. For
each block $i$, make $S_i union P_i$ a clique and add all edges between
$S_i$ and $C_i$\; there are no other edges. Write
$ T = sum_i t_i\,#h(2em) n = sum_i\(t_i + s_i + k_i\). $ Let
$kappa\(G\)$ and $lambda\(G\)$ denote the usual vertex and edge
connectivity. The constructed graph is connected and noncomplete.

#block[
#strong[Theorem 1]. #emph[For the graph just defined,
$ iota_t(G,r)= 2 q\,#h(2em) kappa\(G\)= min_i min(t_i,s_i)\, $ and
$ lambda\(G\)= min_i {t_i s_i, k_i+s_i-1, T-1+s_i, t_i(T-t_i)} . $
In particular, when the parameters are uniform
$t_i=t, s_i=s, k_i=k$, the last formula becomes
$ lambda\(G\)= min {t s,k+s-1,q t-1+s,(q-1)t^2} . $]

]
#block[
#emph[Isolation.] Every block contains a private $r$-clique. To meet its
closed neighborhood an isolating set must meet $S_i union P_i$. Any
selected vertex in that set has all its neighbors inside the block
$C_i union S_i union P_i$, and it must have a selected neighbor. At
least two vertices are thus selected in every block. On the other hand,
a connector and a support vertex in each block together give a total
dominating set of size $2 q$, which is also total $r$-clique isolating.
This generalizes the counting mechanism of Xiao and Zhang @xiao, Lemma
2.2.~◻

]
#block[
#emph[Vertex connectivity.] Let $h = min_i min(t_i,s_i)$. Deleting
fewer than $h$ vertices leaves at least one support and one connector in
each block. Every surviving local vertex is connected to a surviving
support and then to the surviving complete core. Thus the remaining
graph is connected. Deletion of all support vertices of block $i$
separates its private vertices from the rest of the graph. Deletion of
all its connectors separates its entire local clique. Both witnesses
leave nonempty parts on either side because $q gt.eq 2$. The least such
cut has size $h$.~◻

]
= Four types of edge cuts
<four-types-of-edge-cuts>
We prove the edge formula directly by a nontrivial partition of the
vertices. There are four explicit cuts yielding the upper bounds:

- Separating $S_i union P_i$ costs $t_i s_i$: these are its only
  external edges.

- Isolating a private vertex costs its degree $k_i + s_i - 1$.

- Isolating a connector costs its degree $T - 1 + s_i$.

- Separating the whole $i$-th block costs $t_i\(T - t_i\)$: all crossing
  edges are between connector groups.

Set $L$ equal to the minimum of these four quantities over all blocks.
We show that every nontrivial partition has at least $L$ crossing edges.

#emph[Case 1: a local clique is split.] If both sides meet
$S_i union P_i$, writing their positive sizes as $a\,b$, the cut
contains $a b gt.eq a + b - 1 = k_i + s_i - 1 gt.eq L$ local edges.

#emph[Case 2: neither any local clique nor the core is split.] All connectors lie
on one side. The opposite side is nonempty and hence contains an entire
local clique. Its interface contributes $t_i s_i gt.eq L$ crossing
edges.

#emph[Case 3: no local clique is split, but a connector group is split.]
The two parts of the complete core contribute at least $T - 1$ crossing
edges, by the same product inequality as in Case 1. Some connector of
the split group $C_i$ lies opposite its entire support set. It
contributes another $s_i$ interface edges, distinct from those within
the core. The total is at least $T - 1 + s_i gt.eq L$.

#emph[Case 4: the core is split, but every connector group lies entirely
on one side.] Let $a lt.eq b$ be the core-part sizes, so $a + b = T$.
Choose a connector group $C_i$ on the smaller side. Then
$t_i lt.eq a lt.eq b$, and
$ a b - t_i\(T - t_i\)=\(a - t_i\)\(b - t_i\)gt.eq 0 . $ The complete
core contributes at least $t_i\(T - t_i\)gt.eq L$ edges.

These cases cover every partition, irrespective of ties or multiple
split groups. Every disconnecting edge deletion removes all crossing
edges of a nontrivial partition: take the vertex set of one connected
component of the surviving graph. Thus at least $L$ edges must be
deleted, proving the exact formula. The formal development checks
individual controlling regimes and the next failing connectivity
threshold.

= Uniform families at prescribed connectivity
<uniform-families-at-prescribed-connectivity>
Fix $q gt.eq 2$, $k gt.eq r gt.eq 1$, and a required edge threshold
$ell gt.eq 1$. The exact uniform feasibility conditions are
$t s>=ell, quad k+s-1>=ell, quad q t-1+s>=ell, quad (q-1)t^2>=ell.$
For a fixed positive $t$ satisfying the last condition, the least
feasible support size is
$ s_min = max { 1, ell+1-k, ceil(ell/t), ell+1-q t } . $
Consequently exact uniform order optimization amounts to minimizing
$q(k+t+s_min)$ over eligible positive connector sizes.

When $k = r gt.eq 3$ and the required vertex connectivity is
$ell gt.eq 2$, take $s = t = ell$. Then $kappa\(G\)= ell$ and the
isolation ratio is $2\/\(r + 2 ell\)$, attained for all $q gt.eq 2$. It
follows that a universal upper bound on isolation for those graph orders
cannot have a smaller coefficient.

For edge connectivity $ell gt.eq 2$, take $t = 1\,s = ell$,
$q gt.eq ell + 1$. Then $lambda\(G\)= ell$, $n = q\(r + ell + 1\)$, and
$iota_t = 2 q$. When $ell = a^2$, $a gt.eq 2$, the balanced interface
$t = s = a$ gives exact $lambda = ell$ if $q gt.eq a + 1$ and
$r + a gt.eq a^2 + 1$, reducing the order to $q\(r + 2 a\)$. In the
regime $2 r lt.eq ell + 2$, $q gt.eq 2$, $2 q gt.eq ell + 1$, the choice
$t = 2\,s = ell + 1 - r$ gives exact $lambda = ell$ at order
$q\(ell + 3\)$. These examples concern lower bounds in the general
extremal problem.

= A strict heterogeneous advantage
<a-strict-heterogeneous-advantage>
#block[
#strong[Theorem 2]. #emph[Let $q\,m gt.eq 2$ be integers and set
$ell =\(q - 1\)m^2 + 1$. Among graphs of Theorem 1 with $q$ blocks,
$k_i gt.eq 3$ and $lambda\(G\)gt.eq ell$, the minimum order is
$q\(ell + m + 1\)+ 1$. Among uniform parameters the minimum is
$q\(ell + m + 2\)$. Both orders are attained with exact edge
connectivity $ell$ and total triangle isolation number $2 q$\; the
heterogeneous optimum has vertex connectivity $m$. The order saving is
$q - 1$.]

]
#block[
#emph[Proof.] In every block the private-vertex cut forces
$k_i + s_i gt.eq ell + 1$. If $T lt.eq q m$, some $t_i lt.eq m$. The
corresponding whole-block cut contradicts edge connectivity:
$ t_i\(T - t_i\)lt.eq t_i\(q m - t_i\)lt.eq m\(q m - m\)= ell - 1 . $
For the second inequality, subtract its left side from its right side to
obtain the nonnegative product $\(m - t_i\)\(q m - m - t_i\)$.
Consequently $T gt.eq q m + 1$ and
$ n = T + sum_i\(k_i + s_i\)gt.eq q m + 1 + q\(ell + 1\). $

To attain the bound choose $t_i = m$ for $q - 1$ groups, $t_i = m + 1$
for one group, and $s_i = ell - 2\,k_i = 3$ in every block. Then
$T = q m + 1$. Since $ell gt.eq 5$, $m gt.eq 2$, each interface has at
least $ell$ edges. The private degrees equal $ell$ and the connector
degrees satisfy $T - 1 + s_i gt.eq ell$. The two whole-block cut sizes
are $ m\(\(q - 1\)m + 1\)\,#h(2em)\(m + 1\)\(q - 1\)m\, $ both at least
$ell$. The exact formula gives $lambda = ell$. Because
$ell - 2 gt.eq m$, the vertex connectivity is $m$. The order is the
required lower bound.

For uniform parameters the whole-block cut forces
$\(q - 1\)t^2 gt.eq ell$, hence $t gt.eq m + 1$. The private-degree
condition gives $k + s gt.eq ell + 1$, proving
$n gt.eq q\(ell + m + 2\)$. The uniform choice
$t = m + 1\,s = ell - 2\,k = 3$ satisfies all four inequalities,
attaining the lower bound and $lambda = ell$. By Theorem 1 both
witnesses have isolation number $2 q$. Their order difference is
$q - 1 > 0$.~◻

]
For $q = m = 2$, the target is $ell = 5$, and the heterogeneous optimum
uses connector groups of sizes 2 and 3, with three support and three
private vertices in each block. Its order is 17, exact edge connectivity
is 5, vertex connectivity is 2, and total triangle isolation is 4. The
uniform minimum at the same edge threshold and isolation is 18, with
both connector groups of size 3. In particular the gain is not merely
asymptotic.


= General exact heterogeneous order at high edge connectivity

Define $T_*$ to be the least integer $T>=q$ such that
$ floor(T/q)(T-floor(T/q))>=ell. $
The minimum exists, since the expression grows without bound along multiples of $q$. It is nondecreasing for $T>=q$: writing $a=floor(T/q)$, increasing $T$ by one either leaves $a$ fixed and increases $T-a$, or increases $a$ by one and leaves $T-a$ unchanged.

*Theorem 3.* Let $q>=2$, $r>=2$, $ell>=2r-2$ be integers. Among the heterogeneous constituent graphs in Theorem 1 with $q$ blocks, private sizes $k_i>=r$, and $lambda(G)>=ell$, the exact least order is
$ n_min=q(ell+1)+M, quad M=max{T_*,2q,r}. $
It is attained by balanced connector groups with sum $M$, and uniformly $s_i=ell+1-r$, $k_i=r$. This attaining graph has exact connectivity
$ lambda(G)=ell, quad kappa(G)=min{floor(M/q),ell+1-r}, $
and $iota_t(G,r)=2q$. The attaining connector total $M$ need not be the connector total of every minimizer.

*Proof.* The private-vertex cut implies $s_i+k_i>=ell+1$. We prove three lower bounds on excess over $q(ell+1)$.

_Connector capacity._ Let $T=sum_i t_i$, $a=floor(T/q)$. Some group has $t_i<=a$, and its whole-block cut gives
$ ell<=t_i(T-t_i)<=a(T-a). $
The last difference is $(a-t_i)(T-a-t_i)>=0$, since $q>=2$ and $t_i<=a$. Hence $T>=T_*$ and $n>=q(ell+1)+T_*$.

_At least two excess vertices per block._ A block with $t_i>=2$ has order at least $ell+3$. If $t_i=1$, its interface forces $s_i>=ell$, and $k_i>=r>=2$, so its order is again at least $ell+3$. Summation gives $n>=q(ell+1)+2q$.

_Large private cliques._ If $T>=r$, the private-degree inequality already gives $n>=q(ell+1)+r$. If $T<r$, every connector degree requires $s_i>=ell+1-T$. Since $k_i>=r$, each local clique exceeds the baseline $ell+1$ by at least $r-T$, so
$ n>=T+q(ell+1+r-T)>=q(ell+1)+r. $
Combining these inequalities gives the claimed lower bound.

For attainment let $a=floor(M/q)$, assigning $a$ connectors to each group and one extra connector to exactly $M-q a$ groups. Each group has size at least $a>=2$. Take $s=ell+1-r>=r-1>=1$, $k=r$ for all groups. All four cut inequalities are satisfied:

- $t_i s>=2(ell+1-r)>=ell$, by the high-edge assumption.
- $k+s-1=ell$, so the private-degree cut is exact.
- $M-1+s=ell+M-r>=ell$.
- Since $M>=T_*$, monotonicity gives $a(M-a)>=ell$. For each group $t_i>=a$ and $M-t_i>=a$ since at least one other group has at least $a$ connectors. Thus
  $ t_i(M-t_i)-a(M-a)=(t_i-a)(M-t_i-a)>=0. $

Theorem 1 gives exact edge connectivity $ell$, the specified vertex connectivity (at least one group has exactly $a$ connectors, since the remainder is less than $q$), and isolation $2q$. The order is $M+q(ell+1)$, proving attainment.

== Examples and the scope of the high-edge condition

The formula identifies the competing mechanisms rather than assuming that connector capacity dominates. Representative cases are

#table(columns:(auto,auto,auto,auto,auto,auto,auto),align:right,table.header([$q$],[$r$],[$ell$],[$T_*$],[$M$],[$n_min$],[$kappa$]),[3],[2],[2],[3],[6],[15],[1],[5],[3],[4],[5],[10],[35],[2],[2],[10],[18],[9],[10],[48],[5],[2],[3],[5],[5],[5],[17],[2])

The final column describes the balanced attaining graph. In the first example, three blocks each with one connector, two supports and two private vertices also give order 15 and edge connectivity 2. Thus the minimizing connector total is not claimed unique. For $q=2,r=5,ell=2$ the expression would instead predict 11 if applied outside its hypothesis, but no such order is possible: each block has at least seven vertices. The native proof explicitly rejects this invalid extrapolation.

The earlier one-group increase is obtained by taking $r=3$, $ell=(q-1)m^2+1$. At $T=q m$ the balanced capacity is $ell-1$, and at $T=q m+1$ it is $m((q-1)m+1)>=ell$. Therefore $T_*=q m+1$, $M=T_*$ for $q,m>=2$. This recovers the exact heterogeneous minimum of Theorem 2; the independently established uniform minimum there still gives the strict saving $q-1$. The general formula is only for the constituent model and does not assert a general uniform minimum.

= Local optimization for all edge thresholds
<local-optimization-for-all-edge-thresholds>
The high-edge formula exploits the fact that taking two connectors per
group allows the degree constraints to dominate local interface costs.
For general $ell$ the integer hyperbola $t s gt.eq ell$ can instead be
decisive.

Fix $q\,r\,ell gt.eq 2$. Let the total connector count be $T gt.eq q$
and the local connector count be a positive integer $t lt.eq T$. Define
$ d = max { 1\,ell + 1 - r }\,#h(2em) D_T = max { d\,ell + 1 - T }\,#h(2em) f_T\(t\)= max { D_T\,ceil(ell\/t) } . $

#block[
#strong[Theorem 4] (Exact local support/private minimum). #emph[Under
the three local cut conditions $t s gt.eq ell$, $k + s - 1 gt.eq ell$,
$T - 1 + s gt.eq ell$, with $s gt.eq 1$, $k gt.eq r$, the least possible
$s + k$ is $r + f_T\(t\)$. It is attained at $k = r\,s = f_T\(t\)$.]

]
#block[
#emph[Proof.] Transfer the excess $k - r$ private vertices to the
support group, leaving the total local size unchanged: set
$s' = s + k - r$, $k' = r$. The product and connector-degree constraints
only improve, and the private-degree constraint is unchanged. Hence
there is an optimum with exactly $r$ private vertices. The remaining
three constraints and positivity are exactly $s' gt.eq f_T\(t\)$, which
is attained by equality. This is a local size equality; whole-block cuts
still have to be checked for global connectivity.~◻

]
The same observation lets us solve the local-order problem with no
prescribed connector size. For positive $x\,y$, $x y gt.eq ell$,
$y gt.eq d$, put
$ p_0 = min { p gt.eq 2 : floor(p\/2) ceil(p\/2) gt.eq ell } . $
Then the minimum of $x + y$ is
$ p = cases(delim: "{", p_0\, & d lt.eq ceil(p_0\/2)\,, d + ceil(ell\/d)\, & d > ceil(p_0\/2) .) $
An attaining pair $\(a\,b\)$ is given, in the first branch, by
$b = max { d\,floor(p_0\/2) }$, $a = p_0 - b$\; in the second
branch $b = d$, $a = ceil(ell\/d)$.

Indeed, the product of positive integers at fixed sum is maximized by
their balanced sizes. Thus every feasible pair has sum at least $p_0$.
In the first branch the chosen pair has those balanced sizes (up to
order) and satisfies the support floor. In the second branch the support
floor lies above the larger balanced half. Here $d^2 gt.eq ell$, so
$ceil(ell\/d) lt.eq d$. If a feasible pair had sum
$P < d + ceil(ell\/d) lt.eq 2 d$, its support $y gt.eq d > P\/2$
would imply $ x y = y\(P - y\)lt.eq d\(P - d\)< ell\, $ a contradiction.
Equality is attained at the prescribed second-branch pair.

#block[
#strong[Theorem 5] (Many-block exact minimum). #emph[For
$q\,r\,ell gt.eq 2$, define $d\,p\,\(a\,b\)$ as above. Every feasible
constituent graph has order at least $q\(r + p\)$. If the two remaining
cut inequalities at the canonical local pair hold,
$ ell lt.eq q a - 1 + b\,#h(2em) ell lt.eq a\(q a - a\)\, $ this lower
bound is the exact global family minimum, attained by uniform groups
$t_i = a\,s_i = b\,k_i = r$. The gate always holds when
$q gt.eq ell + 1$. The attaining graph has $lambda gt.eq ell$,
$kappa = min\(a\,b\)$ and total isolation $2 q$.]

]
#block[
#emph[Proof.] For each block, transfer its private excess to support as
above. In particular its resulting support has size at least $d$, and
the interface product is at least $ell$. Thus the total order of each
block is at least $r + p$. Summing gives the lower bound. The canonical
pair already satisfies both the private-degree and interface cut
constraints; its total connector count is $q a$. The two displayed
conditions are precisely the connector-degree and whole-block cuts at
this uniform choice. Hence the gate is sufficient. If $q gt.eq ell + 1$,
then $q a - 1 + b gt.eq q gt.eq ell$ and
$a\(q a - a\)=\(q - 1\)a^2 gt.eq ell$, so the gate holds. The exact
graph formulas from Theorem 1 give the stated thresholds and
isolation.~◻

]
The gate is sufficient for attainment by this canonical pair; we do not
conclude that its failure prevents another equally small graph. Also the
edge threshold of the attaining graph here is at least $ell$, not always
exactly $ell$.

For example, $q = 3\,r = 5\,ell = 2$ gives $d = 1\,p_0 = 3$ and least
order $3\(5 + 3\)= 24$. For $q = 17\,r = 10\,ell = 16$, the floor
$d = 7$ is active: $p_0 = 8$, $p = 7 + ceil(16\/7) = 10$, giving
exact least order $17\(10 + 10\)= 340$.

= Fixed connector totals: where balancing works and fails
<fixed-connector-totals-where-balancing-works-and-fails>
At fixed $T$, the graph family is feasible at edge threshold $ell$ if
and only if
$ T gt.eq q\,#h(2em) floor(T\/q)\(T - floor(T\/q)\)gt.eq ell . $
Necessity follows from a smallest connector group and its whole-block
cut, as in the high-edge proof. For sufficiency choose balanced
connector sizes and take $s_i = f_T\(t_i\)\,k_i = r$. The whole-block
constraints hold by the balanced-capacity inequality and the other three
cuts hold by the local minimum theorem. This eliminates the existence
question for arbitrary prescribed totals, without assuming balanced
groups minimize the order.

#block[
#strong[Theorem 6] (Exact fixed-total optimum for thresholds two and
three). #emph[If $q\,r gt.eq 2$, $ell in { 2\,3 }$ and $T$ is feasible,
the minimum order over all connector allocations with total $T$, and
over balanced allocations with total $T$, is the same:
$ T + q r + max { q D_T\,q\(ell + 1\)- T } . $]

]
#block[
#emph[Proof.] For $ell = 2\,3$ and positive integer $t$, direct
evaluation at $1 lt.eq t lt.eq ell$ and at $t > ell$ gives
$ f_T\(t\)= max { D_T\,ell + 1 - t } . $ Summing yields both lower
bounds $sum_i f_T\(t_i\)gt.eq q D_T$ and
$sum_i f_T\(t_i\)gt.eq q\(ell + 1\)- T$. The formula follows if their
maximum is attained.

Balanced sizes are $floor(T\/q)$ and possibly its successor.
The breakpoint $ell + 1 - D_T$ is an integer. If the smaller balanced
size is at or above it, each term is $D_T$. Otherwise the larger size is
at or below the breakpoint, and each term equals $ell + 1 - t_i$
(including equality at the breakpoint). Thus the sum attains the larger
lower bound. Local minima are simultaneously feasible by the preceding
feasibility statement. This establishes exact order in both classes.~◻

]
#block[
#strong[Theorem 7] (First fixed-total imbalance). #emph[For
$q = 2\,r = 4\,ell = 4\,T = 6$, the exact fixed-total minimum is 17,
while the balanced fixed-total minimum is 18. The 17-vertex witness has
connector sizes $\(2\,4\)$, support sizes $\(2\,1\)$, private sizes
$\(4\,4\)$, with $lambda = 4\,kappa = 1\,iota_t = 4$. For the same
$q\,r\,ell$, the global minimum over all totals is 16.]

]
#block[
#emph[Proof.] The given unbalanced allocation satisfies all four cut
conditions at $ell = 4$, with interface products both exactly four.
Formula (Theorem 1) gives its remaining invariants and the order is
$6 +\(2 + 4\)+\(1 + 4\)= 17$. A smaller order at total six would leave
at most ten local vertices; since each local support/private set has at
least five vertices, both would have one support and four private
vertices. Each interface would require at least four connectors,
contradicting their sum of six. Balanced connectors are $\(3\,3\)$\;
each requires at least two supports, so the least balanced order is
$6 + 2\(4 + 2\)= 18$, and this is attained.

For a variable total, every block has local pair sum at least four
because $t s gt.eq 4$\; the many-block lower bound gives at least
$2\(4 + 4\)= 16$ vertices. The allocation $t_i = s_i = 2\,k_i = 4$
attains this bound, with total four connectors and exact $lambda = 4$.~◻

]
For these parameters feasibility also excludes $T < 4$. At $T = 4$ both
minimum orders are 16; at $T = 5$ both are 17. To see the latter, the
balanced allocation $\(2\,3\)$ requires two supports in each block,
giving 17, whereas $\(1\,4\)$ requires at least four and one
respectively, giving 18. The formal controls verify all these
thresholds. Thus six is the first feasible total at which balancing
fails for these parameters. Threshold four is the first possible
nontrivial fixed-total failure by the preceding theorem. This does not
prove any failure of global balancing when $T$ may vary; the actual
global optimum in this example is balanced.

The high-edge, gated local and fixed-total theorems distinguish three
optimization mechanisms. They do not give a universal closed formula for
every low threshold outside the gate.


= Formal proof
<formal-proof>
The Lean implementation uses native finite simple graphs in Mathlib. The
vertex threshold requires connectivity after every deletion of fewer
than the requested number of vertices, using induced graphs. The edge
threshold similarly concerns actual erased edges. The native isolation
predicate gives the least size of a subset satisfying both conditions of
the mathematical definition.

For the edge lower bound the proof reasons through reachability in the
surviving graph. Local cliques remain internally reachable after a
subthreshold deletion by the cross-part product inequality; a surviving
support-to-core interface connects each local clique to its connector
group. If the global core had a reachability partition, its crossing
edges and, when needed, additional interface edges would be distinct
elements of the erased set. These are precisely the lower-bound cases
above. Upper bounds delete explicit sets of vertices or edges; they do
not rely on an external cut oracle. Parameter minima and attainments are
proved using finite sums and natural-number inequalities.

The 32-source verified closure comprises ten original native modules, five exact uniform-connectivity modules, eight variable-connectivity and optimization modules, four general high-edge order modules, and five low-edge and fixed-total modules. The respective native reports contain 32, 30, 38, 23 and 31 axiom results (including rechecks), using only standard axioms or subsets thereof. The last independent import reports 15 named results. Main declarations are `BlockIsolation.exact_uniform_original`,
`BlockIsolation.uniform_actual_minimum`, and in namespace
`BlockIsolation.Variable`, the following:

- `exact_variable_original`\;

- `actual_variable_minimum`\;

- `exact_native_order_comparison`\;

- `exact_native_small_orders`\;

- `actual_small_control`;
- `original_high_edge_family_order`;
- `general_actual_attained`;
- `fixed_support_lower`;
- `fixed_support_attains`;
- `local_pair_minimum`;
- `local_actual_minimum`;
- `abundant_blocks_minimum`;
- `fixed_total_nonempty_iff`;
- `small_fixed_balanced_minima`;
- `fixed_total_balance_failure`;
- `global_counter_parameters_minimum`.

These quantify over actual native graph predicates and include both the
minimum witness and arbitrary feasible competitors. The concrete
17-vertex control checks exact connectivity by rejecting the next higher
threshold. The general-order controls also exclude order 14 for the $q=3,r=2,ell=2$ case, verify a true 15-vertex witness, and reject the low-$ell$ extrapolation at $q=2,r=5,ell=2$. Low-edge controls verify actual orders 24 and 340 in the gated regimes, and the strict fixed-total imbalance with 17 absent from the balanced order set; the same parameters have global least order 16. The proof uses Lean 4.38.0-rc2 and a fixed Mathlib revision.
No finite graph search is needed. See the artifact record for precise
source and verification.

The universal sharp upper bound of Problem 4.2 in @xiao remains an
independent question.

#bibliography("references.bib",style:"ieee",title:"References")
