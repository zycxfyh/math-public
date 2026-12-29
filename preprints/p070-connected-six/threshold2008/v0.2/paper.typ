#set page(paper: "us-letter", margin: (x: 1.2in,y: .78in), numbering: "1")
#set text(font: "New Computer Modern",size: 10.5pt)
#set par(justify: true,leading: .50em)
#align(center)[#text(size:15pt,weight:"bold")[Reducing the threshold for connected edge-partition counterexamples from 53868 to 1204]

29 December 2026, version 0.2]

*Abstract.* The construction of Claude and Davis (27 December 2026) refutes the Jünger–Reinelt–Pulleyblank connected edge-partition conjecture for part sizes at least 53868. A local port count rather than a global edge count permits much smaller block deficits in the same construction. A refined inside-part argument saves three additional edges of hub slack. We obtain simple cubic graphs that are both 3-vertex-connected and 3-edge-connected, with exactly $267 s$ edges and no connected $s$-partition, for every $s>=1204$. The residue-specific thresholds for $s equiv 0,1,2 mod 3$ are 1206, 1072 and 938, respectively. The resulting theorem and its arithmetic are formally checked in Lean, building on the existing formalization by Hossain and Claude.

= The improvement
<the-improvement>
For a positive integer $s$, an $s$-partition divides the edge set into
nonempty connected edge sets, all of size $s$ except possibly one of
smaller size. The conjecture attributed to Jünger, Reinelt and
Pulleyblank #cite(<jrp>) is that every 3-edge-connected graph has such a
partition for every $s$\; see #cite(<bbmm>, supplement:[Conjecture 1.1]). Claude and Davis
#cite(<davis>) already refuted the conjecture for all $s gt.eq 53868$ using a
construction on a fixed bipartite cubic skeleton. Their corresponding
formal theorem was supplied by Hossain and Claude #cite(<hossain>)\; we retain
this construction and improve its sufficient numerical threshold.

#block[
*Theorem 1.* Suppose that one of the following conditions holds:

#align(center)[#table(columns:4,align:center,inset:(x:9pt,y:3pt),stroke:none,[residue of $s$],[0],[1],[2],[minimum $s$],[1206],[1072],[938])]
 Then a finite simple cubic
graph exists that is both 3-vertex-connected and 3-edge-connected, has
exactly $267 s$ edges and admits no $s$-partition. In particular the
conclusion holds for every $s gt.eq 1204$.

]
The first version of this note reduced the threshold to 2008. The uniform sufficient threshold now improves upon 53868 by a factor of
$53868\/1204 approx 44.74$. We make no assertion of an optimal
threshold. This result uses a different replacement family from the
two-terminal six-partition characterization.

= The inherited construction
<the-inherited-construction>
We use the notation and skeleton of #cite(<davis>, supplement:[Sections 2--4]). Its
bipartition $A\,C$ has $n = 134$ vertices on either side. It is a simple
3-edge-connected cubic graph $B$. The five disjoint substitutions of the
vertex-deleted Ellingham--Horton graph of order 54 #cite(<eh>) give the
essential obstruction: every connected subgraph of $B$ has at least five
vertices of degree different from two, counting omitted vertices as
having degree zero. This is the cited construction's Lemma 2.

For each $c in C$, replace $c$ by three ports and two hubs; each port
joins both hubs and the corresponding neighbour in $A$. Substitute a
vertex-deleted cubic 3-connected graph for each hub, with respective
internal edge counts $h_(c\,1)\,h_(c\,2)$. Let $G_c$ include the two
substituted hubs, the three ports and their six connections. Its three
edges to $A$ are called port edges, and $G_c^(+)$ includes them. The
total number of port edges is $3 n$. As in the original proof, valid hub
sizes are positive multiples of three (at least three); the
substitutions preserve simplicity, cubic degree and 3-connectivity.

We will require deficits and hub sizes satisfying
$ 10 lt.eq d_c < s\,#h(2em) d_c equiv 2 s med\(mod med 3\)\,#h(2em) sum_(c in C) d_c = s + 3 n\, $<eq:deficits>
and
$ h_(c\,1) + h_(c\,2) = 2 s - d_c - 6\,#h(2em) 3 lt.eq h_(c\,i) lt.eq s - 7 . $<eq:hubs>
Thus the number of internal edges of block $c$ is $2 s - d_c$, and the
whole graph has $\(2 n - 1\)s = 267 s$ edges. Any putative partition has
exactly $2 n - 1$ parts, each of size $s$: a smaller final nonempty part
cannot leave a multiple of $s$ edges.

= Port locality
<port-locality>
Assume a partition exists. As in the original proof, an inside part uses
at most one edge at each vertex of $A$, and consequently lies in a
single $G_c^(+)$. Write $I subset.eq C$ for the blocks having such a
part $Q_c$\; the deficit condition ensures at most one per block. The
remaining parts form a set $X$. For $P in X$ write $A_P$ for the
vertices in $A$ incident to at least two edges of $P$ and $C_P$ for the
blocks whose internal edges meet $P$. The sets $A_P$ are nonempty and
pairwise disjoint. In the skeleton, retain a link $a c$ for $P$ if
$a in A_P$ and the corresponding port edge and an internal edge at its
port both belong to $P$. The original Claim 2 establishes that the
resulting graph on $A_P union C_P$ is connected and
$C_P eq.not nothing$. Its proof needs only $s > 3 n$, satisfied here.

#block[
*Lemma 2 (Local port bound).* If a collection of parts uses internal edges only in blocks
of a set $S subset.eq C$, then its total number of port edges is at most
$9\|S\|$.

]
#block[
#emph[Proof.] Ports at blocks of $S$ contribute at most $3\|S\|$.
Consider a selected port edge at a block outside $S$. The part
containing it has no other edge at that port. Since the part is
connected and has more than one edge, there must be another edge of that
part at the endpoint $a$ in $A$. Thus $a in A_P$ for a crossing part
$P$. The connected link graph of $P$ and its nonempty $C_P subset.eq S$
give at least one retained link from $a$ to a block in $S$. The number
of such vertices $a$ is at most $3\|S\|$, by the degree of the vertices
in $S$. At each such $a$, at least one of its three port edges already
leads to $S$, leaving at most two that can lead outside. Hence the
outside contribution is at most $6\|S\|$, as required.~◻

]
To replace the original Claim 3, form the bipartite incidence graph on
$X\,C$ with edges $P c$ for $c in C_P$. Suppose it is disconnected and
take a nonempty proper union of components, with crossing-part set $Y$
and block set $S$. Both $S$ and $C without S$ are nonempty because all
$C_P$ are nonempty. The corresponding crossing parts and the inside
parts $Q_c$ for $c in S inter I$ partition the internal edges of $S$,
plus some $t$ port edges. Their total cardinality gives
$ Delta_S := sum_(c in S) d_c - t = s #scale(x: 120%, y: 120%)[$\($] 2\|S\|-\|Y\|-\|S inter I\|#scale(x: 120%, y: 120%)[$\)$] . $
By Lemma 2 and the deficit conditions, this
multiple of $s$ is at least $\|S\|> 0$. The complementary collection
gives another strictly positive multiple of $s$. Yet their sum equals
$s$, because they partition all port edges and $sum d_c = s + 3 n$. This
is impossible. Hence the incidence graph is connected, so the union $F$
of retained link graphs is connected.

For the original Claim 4, suppose a crossing part with $C_P = { c }$
coexists either with another such crossing part or with $Q_c$. These two
disjoint parts use only internal edges of $c$ and port edges. Their
cardinalities, using Lemma 2, satisfy
$ 2 s lt.eq\(2 s - d_c\)+ 9 < 2 s\, $ again impossible. Thus for a given
singleton $C_P$ the crossing part is unique and its block cannot belong
to $I$.

The strengthened conclusion of Claim 1, proved in Lemma 3 below, gives degree at most two at every $c in I$. There are $2 n - 1$ parts with $\|I\|lt.eq n$ and
$\|X\|lt.eq n$. The original Claim 5 applies to these same
cardinalities, the connected link graphs, the now-connected $F$, and the
singleton exclusion. It bounds the number of degree exceptions of $F$ by
four, contradicting Lemma 2 of the inherited skeleton. The original proof
relied on a global $3 n$ port budget in Claims 3 and 4; the new local
budget discharges both without altering the final argument.

= Recovering three more edges of hub slack
<recovering-three-more-edges-of-hub-slack>
In the first version, the local-port estimate allowed us to reduce the
sufficient deficit from the global port budget to $14$, with each hub
bounded by $s - 10$. The limitation was the proof of the inside-part
degree bound, not the estimate $9\|S\|$. We now prove that the same
inside-part conclusion holds under the weaker assumptions
$ d_c gt.eq 10\,#h(2em) h_(c\,i) lt.eq s - 7 . $

#block[
*Lemma 3 (Inside-part improvement).* For the inherited block construction and a putative
$s$-partition, let a part $Q$ have no crossing at a vertex of $A$. If
$Q$ meets a block $c$, at least one of the three skeleton links at $c$
is absent, even with $h_(c\,i) lt.eq s - 7$.

]
#block[
#emph[Proof.] As in the original Claim 1, $Q$ lies in $G_c^(+)$, because
each vertex of $A$ meets at most one edge of $Q$. Assume all three links
at $c$ are present in the union of retained links. By definition of a
link, for each port $k = 0\,1\,2$, there is a crossing part owning both
the port edge and at least one of the two adjacent hub edges. Choose one
such hub edge $e_k$. It cannot belong to the crossing-free part $Q$. The
three chosen edges are distinct because their port indices are distinct.
Thus
$ E = { e_0\,e_1\,e_2 }\,#h(2em) E inter Q = nothing\,#h(2em)\|E\|= 3 . $
For $i = 0\,1$, the set of edges in $G_c^(+)$ outside the interior of
hub $i$ consists of the other hub's interior, the six hub connections
and the three port edges. Its exact cardinality is
$h_(c\,1 - i) + 9 lt.eq s + 2$. If $Q$ avoided the interior of hub $i$,
then all $s$ edges of $Q$ and the three edges in $E$ would belong to
that same side set. Their disjoint union would have cardinality
$s + 3 > s + 2$, a contradiction. Hence $Q$ meets both hub interiors.

Since $Q$ is connected and cannot cross at a vertex of $A$, it must
contain both hub edges at some one port in order to connect the two
interiors. In the inherited finite edge representation, this is the
connectivity argument separating the two hub sides: an adjacency
changing sides cannot occur within one hub, and an adjacency through $A$
between distinct ports contradicts the crossing-free hypothesis. Thus
the change occurs at a port, forcing both its hub edges into $Q$. But
the link at that port is present by assumption, so one of those hub
edges belongs to a crossing part, a contradiction.

]
This strengthens the degree-at-most-two conclusion of the original Claim
1 without changing the local-port lemma, the connected incidence
argument, or the singleton exclusion. Since both use only $d_c > 9$, the
deficit may now be lowered to $10$.

= Residue arithmetic
<residue-arithmetic>
For residues $0\,1\,2$ of $s$ modulo three, choose $d_0 = 12\,11\,10$,
respectively. Assign $d_0$ to 133 of the 134 blocks and the remaining
block the deficit $ d_(*) = s + 402 - 133 d_0 . $ Its congruence is
$2 s$ modulo three because $134 equiv 2 med\(mod med 3\)$. The condition
$d_(*) gt.eq d_0$ is equivalent to $s gt.eq 134 d_0 - 402$, giving 1206,
1072 and 938, respectively. The exceptional deficit is smaller than $s$,
since $133 d_0 > 402$. Thus the deficit conditions holds.
Split $2 s - d_c - 6$ into two multiples of three differing by at most
three. The larger is at most $\(2 s - d_c - 3\)\/2$. For residue zero,
$d_c gt.eq 12$ makes this at most $s - 7.5$, and the largest multiple of
three is at most $s - 9$. For residue one, $d_c gt.eq 11$ gives at most
$s - 7$, and for residue two, $d_c gt.eq 10$ gives at most $s - 6.5$,
hence at most $s - 8$ by divisibility. Both hubs are therefore at most
$s - 7$. The smaller hub has at least three edges, since $d_c < s$ and
$s gt.eq 938$. All remaining hypotheses hold, including $s > 3 n = 402$.
The consecutive integers 1204, 1205 and 1206 meet the three appropriate
residue guards, and adding three preserves the guards, proving the
uniform result.

= Formalization
<formalization>
We retain the exact MIT-licensed upstream Lean tree #cite(<hossain>) (commit
`27a25a7c8ba6`) and the previous version's local port bound. In this
version four sources (Horton, Skeleton, EdgeGraph and Graph) remain
byte-identical, and only Blocks, the terminal file and ThresholdAudit
are revised. Three prior checked objects are reused, and Graph is
rechecked along with the three changed sources. Its rechecked object is
byte-identical. The native theorem `Setup.inside_degree` uses the exact
owner fibers, the injective choice of three distinct omitted hub edges,
and the inherited side-cardinality identity, with the new slack seven.
The old `Setup.port_bound` is unchanged in scope. The terminal theorems
are

 #block[#text(size:9pt)[`exists_cubic_graph_without_partition` \
`exists_cubic_graph_without_partition_ge1204`]]

in the original partition, regular degree, vertex- and edge-connectivity
definitions. The independent audit checks the boundary instances 938,
1072, 1204 and 1206, including the actual edge counts 250446, 286224 and
321468 for the first three. The guard controls at 935, 1069 and 1203
reject only the sufficient arithmetic predicate, not the existence of
smaller counterexamples. All four dependent native checks were accepted
and the audit records 45 standard/subset axiom reports. The original
skeleton and proof architecture remain those of the cited work; the two
numerical improvements are local counting refinements of that
construction. #emph[Proof artifact.]
#link("https://github.com/zycxfyh/math-public/tree/14c6e45a6d7ad32653c4f57e16028be6e2f6bbee/lean/p070-connected-six/threshold1204")[Immutable Lean source and replay instructions.]

#bibliography("references.bib")
