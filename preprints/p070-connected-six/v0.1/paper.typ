#set page(paper: "us-letter", margin: (x: 1.2in,y: .9in), numbering: "1")
#set text(font: "New Computer Modern",size: 11pt)
#set par(justify: true,leading: .54em)
#align(center)[#text(size:15pt,weight:"bold")[Connected six-edge partitions of the two-terminal inflation of bipartite cubic graphs]

29 December 2026, version 0.1]

*Abstract.* Barát, Blázsik, Máčajová and Mazák constructed simple bridgeless cubic graphs without connected six-edge partitions by replacing the edges of a nonbipartite cubic skeleton by a fixed two-terminal block. We prove the converse for this specific replacement: every finite bipartite cubic skeleton admits a connected six-edge partition after inflation. The construction uses a perfect matching of the skeleton and two explicit partitions of the local block. Together with the previously established necessary condition, this characterizes the partitionable graphs in the original replacement family. The sufficient direction is formally verified in Lean for native finite simple graphs.

= The specific inflation
<the-specific-inflation>
A six-partition of a finite graph is a partition of its edge set into
sets of six edges each, with each set connected on its incident
vertices. Barát, Blázsik, Máčajová and Mazák #cite(<bbmm>, supplement:[Section 6]) construct
the following inflation $G\(S\)$ of a finite simple bridgeless cubic
skeleton $S$. Let $Q_0$ be obtained from $K_(3\,3)$ by deleting one edge
$x y$ and attaching one new terminal to each of $x\,y$. Form the block
$B_0$ from two otherwise disjoint copies of $Q_0$ by identifying
corresponding terminals. There are fourteen vertices and twenty edges in
$B_0$. Replace every edge $a b$ of $S$ by a fresh copy of $B_0$ and two
edges joining $a\,b$ to the two terminals. Terminal labels may be
reversed independently. The old skeleton edge itself is removed. If $S$
has $n$ vertices then the inflated graph has $22 n$ vertices and $33 n$
edges, so its edge count is divisible by six, since a cubic graph has
even order.

In the original paper, Lemma 6.2 shows that if $G\(S\)$ admits a
six-partition then $S$ is bipartite. We establish the sufficient
direction.

#block[
*Theorem 1.* Let $S$ be a finite bipartite cubic simple graph. For every choice of
the terminal labels, the graph $G\(S\)$ admits a connected six-edge
partition.

]
Connectivity or bridgelessness of $S$ is not needed for this sufficient
direction. The same construction also works for cubic bipartite
edge-incidence presentations with parallel skeleton edges, since
distinct skeleton edges receive distinct blocks; the inflated graph
remains simple. In particular, on the original bridgeless simple cubic
domain we can combine the theorem with the cited necessary direction:

#block[
*Corollary 2.* For the replacement family of #cite(<bbmm>, supplement:[Section 6]), $G\(S\)$ has a
six-partition if and only if $S$ is bipartite.

]
= Matching and local pieces
<matching-and-local-pieces>
Write the bipartition of $S$ as $A\,B$. Every subset $U subset.eq A$ has
$3\|U\|$ incident edges, all ending in its neighbour set $N\(U\)$\; each
vertex there has only three incident edges. Therefore
$\|U\|lt.eq\|N\(U\)\|$. By Hall's theorem #cite(<hall>), there is a matching
covering $A$. The equality $3\|A\|=\|E\(S\)\|= 3\|B\|$ makes this a
perfect matching. Mark each matching edge. In the incidence presentation
this counting argument is literally the injection from the three ports
of vertices in $U$ to the three ports of vertices in $N\(U\)$. Each
vertex's three incidences can now be numbered $0\,1\,2$, with its
matching incidence in slot zero. Both endpoint enumerations mark exactly
the same edges.

Label the left terminal by $0$ and the right terminal by $1$. Use
vertices $2\,dots.h\,7$ for the first branch's nonterminal vertices and
$8\,dots.h\,13$ for the second branch's nonterminal vertices. The
skeleton endpoints attached to this block are locally labelled $14\,15$
respectively. The following table lists all the edges of the resulting
block with its two attachments. An index stands for the unordered pair
on the same row. 

#align(center)[#table(columns: 7, inset: (x: 5pt,y: 2pt), align: center, stroke: none,
[i], [0], [1], [2], [3], [4], [5],
[], [(0,2)], [(2,6)], [(2,7)], [(3,5)], [(3,6)], [(3,7)],
[i], [6], [7], [8], [9], [10], [11],
[], [(4,5)], [(4,6)], [(4,7)], [(1,5)], [(0,8)], [(8,12)],
[i], [12], [13], [14], [15], [16], [17],
[], [(8,13)], [(9,11)], [(9,12)], [(9,13)], [(10,11)], [(10,12)],
[i], [18], [19], [20], [21], [], [],
[], [(10,13)], [(1,11)], [(14,0)], [(15,1)], [], [])]

Indices
$0\,dots.h\,19$ are the internal edges and $20\,21$ are the attachments.
The two internal branches are precisely the table of $K_(3\,3) - x y$
with the two terminal edges added, as used in the original construction.

The following local partitions use these indices. The left and right
portions include their respective attachment edges, so their internal
fragment sizes differ from the displayed lengths by one.


#align(center)[#table(columns: 3, inset: (x: 5pt,y: 2pt), align: center, stroke: none,
[], [marked], [unmarked],
[left], [20, 0, 1, 2], [20],
[right], [9, 21, 19, 13, 14, 15], [9, 19, 21],
[interior], [3, 4, 5, 8, 7, 6], [2, 1, 0, 10, 11, 12],
[], [10, 11, 12, 18, 17, 16], [3, 4, 5, 8, 7, 6],
[], [], [13, 14, 15, 18, 17, 16])]

In each column every index from $0$
through $21$ appears exactly once. Every displayed sequence has
consecutive edges sharing a vertex, which verifies connectedness
immediately from the first table. The left and right portions contain
their respective terminal and attachment edge. Thus the internal
fragment sizes are $\(3\,5\)$ on a marked edge and $\(0\,2\)$ on an
unmarked edge. All interior rows already contain six edges.

If the original terminal labels run the other way along an edge, reverse
both terminals of its copy of $B_0$. The branch symmetry exchanges the
two classes of the underlying $K_(3\,3) - x y$, including the
missing-edge endpoints. The local graph is invariant under that reversal
and hence the same fragments can be transported to any given terminal
assignment.

= Assembly of the global partition
<assembly-of-the-global-partition>
Place the left ends of the local tables at vertices of $A$ and the right
ends at vertices of $B$, using reversal if required. At a vertex of $A$,
combine its three left portions into a single group. The marked portion
has four edges and each of the two unmarked portions has one edge,
giving six. They meet at the common skeleton vertex, so the combined
group is connected.

At a vertex of $B$, retain its marked right portion as one group of six
edges. Combine its two unmarked right portions into the other group,
each of length three. Both of these portions meet at the common skeleton
vertex, so this group also is connected. Finally retain every interior
row from every local block as its own connected six-edge group.

Every edge of the inflated graph belongs to one and only one local table
because each internal copy is fresh and the two attachment edges are
distinct. Each local table is partitioned by the displayed rows, and
each row is used precisely once in the global grouping. All the groups
are connected and have six edges. This proves the theorem, including the
arbitrary terminal assignments.

= Formalization and scope
<formalization-and-scope>
The native Lean development models the edge set using an actual finite
set of incidences and represents the local roles by finite types. The
port enumerations are arranged with Hall's theorem, imported from
Mathlib. Each local table is certified to be bijective on the twenty-two
edge identifiers. The grouped slots form a native equivalence between
pairs of a group index and a six-element slot and the actual inflated
simple graph's edge set. Each group's consecutive edge-intersection
chain proves connectedness in the induced line graph, the exact
condition that its edge set is connected on incident vertices.

The theorem `ConnectedSix.cubic_incidence_converse` takes arbitrary
finite incidence sets with three ports at each left and right vertex and
no prespecified matching. The declarations
`original_bipartite_cubic_converse` and `bipartite_cubic_inflation` give
the native simple graph result using a proper Boolean two-colouring and
Mathlib's bipartiteness predicate, respectively. The actual oriented
edge set is equivalent to the original unordered edge set; the split
colour-class vertex types are equivalent to the original vertex type.
The native block reversal is involutive and preserves the edge table.
All nine modules were checked, with 35 standard/subset axiom reports
including nine fresh checks. A true native $K_(3\,3)$ skeleton is a
positive control. The controls reject a duplicate local edge table, a
disconnected edge pair, an invalid two-colouring of a triangle, the
cubic condition on a single edge, and a six-partition of a single edge.
The prior necessary direction is cited, not re-proved by this Lean
development.

The result concerns only the specific two-terminal inflation. It is not
a solution of the general connected edge-partition conjecture for
3-edge-connected graphs. The larger part-size counterexamples announced
on 27 December by Davis and co-workers, with reported Lean formalization
by Hossain #cite(<davis>), give counterexamples for every part size at least
53,868; we have not independently replayed that external formal proof.
In contrast, our result characterizes the six-edge partitionability of
the two-terminal replacement family by completing its sufficient
direction. #emph[Proof artifact.]
#link("https://github.com/zycxfyh/math-public/tree/0496adbbcf8a4ae0909d0dad2a3010e29d0c2fab/lean/p070-connected-six")[Immutable Lean source and replay instructions.]

#bibliography("references.bib")
