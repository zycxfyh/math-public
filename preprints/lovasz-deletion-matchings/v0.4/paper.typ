#set terms(hanging-indent: 1.5em)

#set table(
  inset: 6pt,
  stroke: none
)

#let horizontalRule = line(start: (25%,0%), end: (75%,0%))
// Polyfill divider to allow compiling with typst < 0.15:
#let divider = if "divider" in std { divider } else { horizontalRule }

#show figure.where(
  kind: table
): set figure.caption(position: top)

#show figure.where(
  kind: image
): set figure.caption(position: bottom)

#let content-to-string(content) = {
  if content.has("text") {
    content.text
  } else if content.has("children") {
    content.children.map(content-to-string).join("")
  } else if content.has("body") {
    content-to-string(content.body)
  } else if content == [ ] {
    " "
  }
}
#let conf(
  title: none,
  subtitle: none,
  authors: (),
  keywords: (),
  date: none,
  abstract-title: none,
  abstract: none,
  thanks: none,
  cols: 1,
  margin: (x: 1.2in, y: 1.15in),
  paper: "us-letter",
  lang: "en",
  region: "US",
  font: none,
  fontsize: 11pt,
  mathfont: none,
  codefont: none,
  linestretch: 1,
  sectionnumbering: none,
  linkcolor: none,
  citecolor: none,
  filecolor: none,
  pagenumbering: "1",
  doc,
) = {
  set document(
    title: title,
    keywords: keywords,
  )
  set document(
      author: authors.map(author => content-to-string(author.name)).join(", ", last: " & "),
  ) if authors != none and authors != ()
  set page(
    paper: paper,
    margin: margin,
    numbering: pagenumbering,
    columns: cols
  )

  set par(
    justify: true,
    leading: linestretch * 0.65em
  )
  set text(lang: lang,
           region: region,
           size: fontsize)

  set text(font: font) if font != none
  show math.equation: set text(font: mathfont) if mathfont != none
  show raw: set text(font: codefont) if codefont != none

  set heading(numbering: sectionnumbering)

  show link: set text(fill: rgb(content-to-string(linkcolor))) if linkcolor != none
  show ref: set text(fill: rgb(content-to-string(citecolor))) if citecolor != none
  show link: this => {
    if filecolor != none and type(this.dest) == label {
      text(this, fill: rgb(content-to-string(filecolor)))
    } else {
      text(this)
    }
  }

  if title != none {
    place(top, float: true, scope: "parent", clearance: 4mm, block(below: 1em, width: 100%)[
      #if title != none {
        align(center, block[
            #text(weight: "bold", size: 1.5em, hyphenate: false)[#title #if thanks != none {
                footnote(thanks, numbering: "*")
                counter(footnote).update(n => n - 1)
              }]
            #(
              if subtitle != none {
                parbreak()
                text(weight: "bold", size: 1.25em, hyphenate: false)[#subtitle]
              }
             )])
      }

      #if authors != none and authors != [] {
        let count = authors.len()
        let ncols = calc.min(count, 3)
        grid(
          columns: (1fr,) * ncols,
          row-gutter: 1.5em,
          ..authors.map(author => align(center)[
            #author.name \
            #author.affiliation \
            #author.email
          ])
        )
      }

      #if date != none {
        align(center)[#block(inset: 1em)[
            #date
          ]]
      }

      #if abstract != none {
        block(inset: 2em)[
          #text(weight: "semibold")[#abstract-title] #h(1em) #abstract
        ]
      }
    ])
  }
  doc
}
#show: doc => conf(
  title: [Small counterexamples and rooted bases for vertex-deletion
perfect matchings],
  date: [29 December 2026, version 0.4],
  abstract-title: [Abstract],
  abstract: [For a finite simple graph subject to prescribed vertex
deletions of size at most one, require that every deletion leaves a
perfect matching and that deleting any edge destroys at least one such
requirement. We determine the smallest counterexample to the
Lovász--Plummer degree-count bound for three requirements: seven
vertices. For three distinct singleton roots we classify the basis
graphs under edge addition, insertion of two vertices into an edge, and
addition of an isolated edge: twelve classes with fixed roots and six
classes up to root permutation. For four requirements we prove that the
degree-count bound holds through order twelve and give a thirteen-vertex
nonbipartite counterexample. Thus the smallest possible order for four
requirements is exactly thirteen. At that order we prove that the exact greatest high-degree count is five, classify all minimum-order counterexamples into exactly three graph-isomorphism classes, preserving their roots up to permutation, count exactly 39 classes when all four indices remain fixed, classify the four marked leaf-arm subclass, and at orders five, seven,
nine and eleven we determine the exact greatest high-degree vertex
counts. The finite exclusions, catalogue and explicit constructions are
formally verified in Lean.

],
  pagenumbering: "1",
  cols: 1,
  doc,
)


= Matching requirements and two kinds of minimality
<matching-requirements-and-two-kinds-of-minimality>
Let $G$ be a finite simple graph, and let $Z =\(Z_1\,dots.h\,Z_t\)$ be
subsets of $V\(G\)$ with $\|Z_i\|lt.eq 1$. Call $G$ admissible if
$G - Z_i$ has a perfect matching for each $i$. It is edge-minimal if
every edge is indispensable for at least one of these requirements: for
each $e in E\(G\)$ there is an $i$ for which $\(G - e\)- Z_i$ has no
perfect matching. Put $ h\(G\)=\|{ v in V\(G\): deg_G\(v\)gt.eq 3 }\|. $
The original conjecture of Lovász and Plummer is
$h\(G\)lt.eq r^3 binom(t, 3)$ for nonbipartite edge-minimal graphs with
$\|Z_i\|lt.eq r$. He #cite(<he>), Conjecture 1.2 and Figure 1, disproved it
already for $r = 1\,t = 3$ by a nine-vertex graph with three vertices of
degree three. The results here refine the small counterexample question
rather than disprove that conjecture for the first time.

He #cite(<he>), Theorem 1.4, gives a general degree-count bound and proves the
sharp constant three for the factor of $binom(t, 3)$ when $r = 1$. His
Corollary 4.2 proves that the largest three-singleton-root basis graph
has nine vertices and is unique with roots fixed. Our catalogue
identifies every smaller rooted basis as well.

An edge is #emph[forced] by index $i$ if it lies in every perfect
matching of $G - Z_i$. Edge-minimality says exactly that every edge is
forced by some index. Consequently, for any choice of one witness
matching $M_i$ for each deletion, $ E\(G\)= union.big_(i = 1)^t M_i . $
In particular $Delta\(G\)lt.eq t$. If $\|V\(G\)\|$ is even, every
allowed deletion is empty, and edge-minimality leaves a single perfect
matching. If the order is odd, every deletion is a singleton. These
reductions allow repeated deletions and disconnected graphs. They will
be used in the lower bounds without imposing nonbipartiteness.

For the separate rooted basis question, fix three distinct roots
$x_1\,x_2\,x_3$, and use their singleton deletions. A graph is generated
from another by adding edges, replacing an edge by a path of length
three with two new internal vertices, or adjoining an isolated $K_2$,
keeping the roots fixed. A basis is a minimal admissible graph for the
resulting relation, modulo root-preserving isomorphism. Edge-minimality
is necessary but not sufficient for being a basis: an extra isolated
$K_2$ illustrates the distinction.

= The minimum counterexample for three deletions
<the-minimum-counterexample-for-three-deletions>
#block[
#strong[Theorem 1]. #emph[If $t = 3$ and $G$ is edge-minimal and
admissible with $\|V\(G\)\|< 7$, then $h\(G\)lt.eq 1$. There is a
seven-vertex nonbipartite edge-minimal admissible graph with
$h\(G\)= 2$. Hence seven is the exact smallest order of a counterexample
for $r = 1\,t = 3$.]

]
#block[
#emph[Construction.] Start with a triangle whose vertices are $1\,3\,4$.
Attach the length-two paths
$3 #h(-0.167em) - #h(-0.167em) 6 #h(-0.167em) - #h(-0.167em) 0$ and
$4 #h(-0.167em) - #h(-0.167em) 5 #h(-0.167em) - #h(-0.167em) 2$, and
take singleton deletions $0\,1\,2$. Their perfect matchings are,
respectively, #table(columns:4, [0], [14], [25], [36], [1], [06], [25], [34], [2], [06], [13], [45]) where $a b$ denotes edge ${ a\,b }$. For each
deletion the leaf constraints determine the matching uniquely; after
removing the forced arm edges the remaining two vertices must match. The
union is the whole graph, so every edge is forced for some deletion. The
triangle gives nonbipartiteness, and vertices $3\,4$ are exactly the two
vertices of degree three.~◻

]
The verified lower proof reduces an arbitrary native matching graph to a
finite labelled graph and excludes the remaining small orders by
complete finite matching cases. The even-order reduction eliminates
orders $0\,2\,4\,6$, while order one or three has maximum degree at most
two. The essential odd order is five. One can also see this obstruction
directly: if at most two different roots are used, a union of at most
two matchings has maximum degree at most two. If three roots are
distinct, the roots have degree at most two, and the only candidates for
two high-degree vertices are the two nonroots $u\,v$. Both would have
degree three and must have three different partners across the three
selected matchings.

If $u v$ is an edge, it can occur in at most one selected matching. In
that matching the two retained roots are matched to each other. In the
other two matchings the common third root must use different partners
$u\,v$\; the remaining pairings therefore give the two retained roots
opposite partners in ${ u\,v }$. They replace the matching using $u v$
while avoiding it, contradicting indispensability. If $u v$ is absent,
each nonroot has all three roots as neighbors, giving $K_(2\,3)$\;
deleting any edge still permits a perfect matching after each root
deletion. This also contradicts edge-minimality.

= Complete catalogue for three fixed singleton roots
<complete-catalogue-for-three-fixed-singleton-roots>
#block[
#strong[Theorem 2]. #emph[There are precisely twelve basis classes
fixing the three distinct roots pointwise, and six up to permutation of
the roots. Their order distribution is
#table(columns:6, [Order], [3], [5], [7], [9], [Total], [Fixed roots], [1], [6], [4], [1], [12]). The twelve
representatives are the following two families.]

+ #emph[A triangle with one root assigned to each corner; independently,
  a root either occupies its corner or is placed at the end of a
  length-two arm at that corner.]

+ #emph[A single center, with either all three roots at the ends of
  distinct length-two arms, or one root at the center and the two others
  at the ends of distinct length-two arms.]

]
The triangle family has $2^3 = 8$ subclasses. Its order is $3 + 2 a$,
where $a$ is the number of arms. The center family has four subclasses:
the three choices of a marked center have order five, and the unmarked
center has order seven. Thus the counts are
$1\,\(3 + 3\)\,\(3 + 1\)\,1$. Permuting roots leaves only the number of
arms in the triangle family (four cases) and the choice of whether the
center is marked (two cases).

The completeness argument works with the actual generation relation, not
a previously assumed nine-vertex bound. It uses forced edges to invert
the generation moves. In a basis the graph is edge-minimal; a free
isolated $K_2$ is removable; adjacent unmarked degree-two vertices can
be removed by undoing a two-vertex subdivision when the new shortcut is
absent. The forced-edge constraints exclude a conflicting pre-existing
shortcut. These inverse reductions are compatible with all required
matchings. Conversely, the absence of these local reductions
characterizes a basis because any nontrivial generation chain would end
in one of the three moves; each operation preserves admissibility and
strictly grows the edge count.

The structural classification contracts the disjoint marked-leaf arms of
such a reduced graph. Alternating path and chord arguments force the
retained core to be either a triangle or a singleton. The proof records
precisely how roots are transported through each contraction and leaves
the root assignment injective. The inverse construction is the two
families above, whose admissibility and irreducibility are checked. The
existence of a triangle separates the families intrinsically, and the
leaf status of each marked root distinguishes different arm choices
within a family. These invariants also prove the permutation
classification: an isomorphism must respect core type and marked leaf
count, and conversely the relevant permutation extends to the
corresponding native graph isomorphism.

The formal result uses rooted finite graphs with pointwise root maps;
every admissible basis has exactly one signature and every signature is
realized. It establishes original generation-chain minimality, not only
membership in a list of reduced graphs. In particular it recovers He's
nine-vertex bound and unique largest basis as a consequence of the
complete catalogue.

= Four deletion requirements
<four-deletion-requirements>
#block[
#strong[Theorem 3]. #emph[Let $t = 4$. Every finite simple edge-minimal
admissible graph of order at most twelve satisfies $h\(G\)lt.eq 4$.
There is a nonbipartite edge-minimal admissible graph of order thirteen
with $h\(G\)= 5$. Hence thirteen is the exact minimum counterexample
order for $r = 1\,t = 4$.]

]
#block[
#emph[Construction.] Take two triangles sharing their center $6$: the
triangles have vertices $5\,6\,9$ and $6\,7\,11$. Attach four length-two
arms $ 5 - 8 - 3\,quad 9 - 10 - 2\,quad 7 - 4 - 1\,quad 11 - 12 - 0 . $
The roots are $0\,1\,2\,3$. Removing a root forces its intervening arm
vertex to match the adjacent triangle vertex, and each other arm is
matched at its leaf. The remaining four core vertices have a unique
matching: one triangle has lost a corner, and the surviving corner of
that triangle must match the common center; the two remaining corners of
the other triangle match each other. Thus each deletion has a unique
perfect matching. As the deleted root ranges over the four
possibilities, each of the six triangle edges and all eight arm edges
occur in their union. Hence all edges are forced. The graph contains
triangles and precisely the five core vertices have degree at least
three.~◻

]
For the exclusion, parity leaves odd orders at most eleven; we first
describe the nine-vertex argument, for which the smaller orders have
already been excluded. The proof first compresses repeated roots. If
fewer than four singleton roots remain, the forced-edge union and the
three-root structural analysis exclude five high-degree vertices at
order nine. In the four-distinct-root case the native graph may be
labelled $0\,dots.h\,8$, with roots $0\,1\,2\,3$ after relabeling. A
counterexample can be represented with its first three witness matchings
unique, and with the prescribed lower degree requirements
$ d\(v\)gt.eq 2 quad\(v < 4\)\,#h(2em) d\(v\)gt.eq 3 quad\(4 lt.eq v < 9\). $
These conditions are conclusions of the structural reductions rather
than hypotheses added to the theorem. The proof of the three unique
matching reduction uses the forced-edge incidence bounds, leaf cases,
and alternating cycles in unions of two matchings.

Every perfect matching on the eight retained vertices has one of
$7 dot.op 5 dot.op 3 = 105$ possible matching maps. A relabeling fixing
the roots normalizes the first selected matching to one of three
profiles. For the second matching, only representatives modulo the
stabilizer of the first matching and the roots are needed. The remaining
two matchings range over the complete tables. The checked relabeling
theorem preserves admissibility, edge-minimality, degree counts and
uniqueness of the first three matchings. Therefore every hypothetical
bad graph has a representative in the reduced finite certificate domain.

The certificate stores a rejection for each remaining tuple (or a
rejection already justified at a shorter prefix). There are three
rejection types:

+ An alternative distinct matching for one of the first three deletions,
  all of whose edges are already in the selected union. This contradicts
  the proved uniqueness.

+ A degree deficit that cannot be filled by the remaining matching (or a
  deficit in the full union). Each remaining matching can add at most
  one incident edge to a vertex that it retains, and none at its deleted
  root.

+ An edge outside the union of the first three matchings is omitted by
  another feasible matching for the fourth deletion. Such an edge cannot
  be forced by any of the first three and cannot be forced by the fourth
  either.

These are sound obstructions to an edge-minimal counterexample, and each
predicate is linked to the original native graph and matching semantics.
Integer masks encode exact selected matchings and their unions; the fast
checker is formally proved to imply the original rejection predicate.
The complete certificate uses 382 finite blocks, 102 row-data and
row-proof pairs, and three profiles, with 67,390 checked reasons; the
code checks the finite coverage rather than trusting the generator. The
final theorem transports this order-nine exclusion back to arbitrary
finite vertex types and all allowed deletion sets. Even order ten is
already handled by parity.

For order eleven, there are $9 dot.op 7 dot.op 5 dot.op 3 = 945$ perfect
matching maps for each singleton deletion. A useful exact criterion is
the following. Given a selected union $U$ and the complete list
$cal(P)_i\(U\)$ of perfect matchings of $U - Z_i$, put
$ F_i\(U\)= inter.big_(P in cal(P)_i\(U\)) P . $ Each list is nonempty
because the union contains a prescribed witness for that deletion. Then
edge-minimality is equivalent to $E\(U\)= union.big_i F_i\(U\)$: an edge
outside this union can be avoided by a perfect matching for each
requirement, whereas an edge in the union is indispensable for at least
one. This criterion is entirely combinatorial and can be implemented by
intersections and unions of finite edge masks.

The sharper small-order bounds are independently useful:
$h\(G\)lt.eq 1\,2\,3$ when $\|V\(G\)\|= 5\,7\,9$, respectively. They
follow from the same original hypotheses, without assuming distinct
roots. Low-degree contraction and the nine-vertex bound reduce a
hypothetical eleven-vertex counterexample to four distinct roots, seven
high-degree nonroots, and minimum degree at least two.

Forced-edge incidence counting then gives two unique selected
near-perfect matchings with at most one common edge; the entire graph
has between fifteen and twenty edges. The alternating union of the two
unique matchings is either a path $P_11$, or a path $P_9$ together with
a common $K_2$. Their uniqueness excludes chords between opposite path
parities; in the second case, the external neighbors of the common pair
must have the same path parity. The remaining edges lie in two parity
groups, and each belongs to one of the other two selected matchings.

This gives three normalized profiles and six group tables. In each group
the extra edges are exactly the union of two partial matchings. The
complete partial-matching domain is obtained by closure under addition
of disjoint edges; the proof checks this closure, its initial conditions
and the coverage of all group pairs, including coincident masks. The
union of the two selected masks is symmetric in their order, so only the
upper-triangular pair table is needed. The packed edge-mask
representation has a proved incident-count equality with the graph
degree calculation. The original graph is recovered as the base
alternating path (and, when present, the common pair) together with
these two group unions.

#block[
#figure(
  align(center)[#table(
    columns: 3,
    align: (center,right,right,),
    table.header([Profile], [Group A], [Group B],),
    table.hline(),
    [0], [1218], [210],
    [1], [5370], [36],
    [2], [153], [666],
  )]
  , kind: table
  )

]
The profile tables satisfy the necessary root, degree and edge-count
restrictions. For the $6741$ group-A rows, the certificate uses $250$
explicit alternative-matching requirements and checked inverted group-B
columns. These columns allow a single verified alternative matching to
reject a set of compatible graph pairs, avoiding a separate exhaustive
matching calculation for each pair. The $124$ residual graph pairs give
$153$ additional root-pair cases. Each has a present edge and four
actual perfect matchings avoiding that edge, one for each required
deletion. This directly contradicts edge-minimality by the criterion
above. The native proof establishes both that every hypothetical
eleven-vertex counterexample belongs to one of the profiles and that all
compatible table entries are rejected.

The eleven-vertex exclusion, together with the even-order reduction,
proves the bound through twelve. No unsatisfiability solver output is
used as a mathematical premise of the final proof.

= Sharp counts and distinct minimum counterexamples
<sharp-counts-and-distinct-minimum-counterexamples>
#block[
#strong[Theorem 4]. #emph[For four deletion requirements, the greatest
possible value of $h\(G\)$ at orders $5\,7\,9\,11$ is respectively
$1\,2\,3\,4$, both over all edge-minimal admissible graphs and over the
nonbipartite ones. At order thirteen there exist at least three pairwise
nonisomorphic nonbipartite edge-minimal admissible graphs with
$h\(G\)= 5$.]

]
For the first assertion, the upper bounds were established above. The
witnesses form a single family. Start with triangles $\(0\,1\,2\)$ and
$\(0\,3\,4\)$ sharing vertex $0$. For each $0 lt.eq j < a$, add the
two-edge arm from $1 + j$ via $5 + 2 j$ to $6 + 2 j$, where
$0 lt.eq a lt.eq 4$. For the four deletions indexed by $i = 0\,1\,2\,3$,
delete $6 + 2 i$ if $i < a$, and otherwise delete $1 + i$. Each retained
arm is forced from its leaf, or in the deleted-leaf case from its middle
vertex to the corresponding corner. The remaining core has the unique
matching described in the thirteen-vertex construction. The four unique
matchings cover every edge. The graph contains triangles and has exactly
$a + 1$ vertices of degree at least three at order $5 + 2 a$. Taking
$a = 0\,1\,2\,3$ attains the four upper bounds; taking $a = 4$ is only a
lower witness at order thirteen, not an asserted maximum there.

For the second assertion use the preceding thirteen-vertex construction
and two additional graphs $A\,B$ on vertices $0\,dots.h\,12$. Let their
shared ten edges be
$ E_0 = {\(1\,4\)\,\(4\,7\)\,\(7\,11\)\,\(5\,8\)\,\(5\,9\)\,\(2\,10\)\,\(9\,10\)\,\(3\,8\)\,\(6\,0\)\,\(0\,12\)} . $
The additional edges are
$ E\(A\)without E_0 & = {\(6\,7\)\,\(6\,11\)\,\(12\,5\)\,\(12\,9\)}\,\
E\(B\)without E_0 & = {\(6\,7\)\,\(6\,5\)\,\(12\,11\)\,\(12\,9\)} . $
Use singleton deletions $11\,1\,2\,3$ for both graphs. The following
table lists ordered pairs in their unique matching elimination order. At
every step the first endpoint has just one remaining neighbor, the
second endpoint; removing both gives the next forced step.

#block[
#figure(
  align(center)[#table(
    columns: 3,
    align: (center,center,left,),
    table.header([Graph], [Root], [Successive forced pairs],),
    table.hline(),
    [A], [11], [$\(1\,4\)\,thin\(2\,10\)\,thin\(3\,8\)\,thin\(7\,6\)\,thin\(0\,12\)\,thin\(5\,9\)$],
    [A], [1], [$\(4\,7\)\,thin\(2\,10\)\,thin\(3\,8\)\,thin\(11\,6\)\,thin\(0\,12\)\,thin\(5\,9\)$],
    [A], [2], [$\(10\,9\)\,thin\(1\,4\)\,thin\(3\,8\)\,thin\(5\,12\)\,thin\(0\,6\)\,thin\(7\,11\)$],
    [A], [3], [$\(8\,5\)\,thin\(1\,4\)\,thin\(2\,10\)\,thin\(9\,12\)\,thin\(0\,6\)\,thin\(7\,11\)$],
    [B], [11], [$\(1\,4\)\,thin\(2\,10\)\,thin\(3\,8\)\,thin\(7\,6\)\,thin\(0\,12\)\,thin\(5\,9\)$],
    [B], [1], [$\(4\,7\)\,thin\(2\,10\)\,thin\(3\,8\)\,thin\(11\,12\)\,thin\(0\,6\)\,thin\(5\,9\)$],
    [B], [2], [$\(10\,9\)\,thin\(1\,4\)\,thin\(3\,8\)\,thin\(5\,6\)\,thin\(0\,12\)\,thin\(7\,11\)$],
    [B], [3], [$\(8\,5\)\,thin\(1\,4\)\,thin\(2\,10\)\,thin\(9\,12\)\,thin\(0\,6\)\,thin\(7\,11\)$],
  )]
  , kind: table
  )

]
The pairs cover every retained vertex, and the four matchings in each
graph together cover its fourteen edges. This establishes admissibility
and edge-minimality. Both graphs have precisely five high-degree
vertices and maximum degree three, while the earlier windmill has
maximum degree four. Graph $A$ contains two triangles; graph $B$
contains none, but it contains the odd cycle $6\,7\,11\,12\,0\,6$.
Maximum degree and triangle existence are isomorphism invariants, so the
three graphs are pairwise nonisomorphic even without marking the
deletion roots. These three examples establish at least three minimum-order classes; their exhaustiveness is proved in the final classification section.

= Three fixed-root signatures when all four roots have leaf arms
<three-fixed-root-signatures-when-all-four-roots-have-leaf-arms>
Before proving exhaustiveness of the three examples, we give the exact classification of a useful restricted class.

#block[
#strong[Theorem 5.] Let $G$ be a finite simple graph of order thirteen, with four
distinct specified singleton deletion roots $x_1, dots.h, x_4$. Suppose
each $x_i$ is a leaf with neighbour $y_i$ of degree two. Assume that $G$
is admissible and edge-minimal for the four prescribed deletions and
that $h\(G\)> 4$. Then, up to graph isomorphism fixing the root labels,
$G$ is obtained by subdivided leaf attachments to a bowtie (two
triangles with a common central vertex), one arm at each of its four
noncentral vertices. Exactly three root-fixed signatures occur,
distinguished by the pairing of the roots whose attachments lie on the
same triangle:
$ 12 divides 34 thin #h(2em) 13 divides 24 thin #h(2em) 14 divides 23 . $ Each
signature is attained by an admissible edge-minimal nonbipartite graph
of order thirteen with $h\(G\)= 5$. Allowing a permutation of the four
root labels makes these three signatures one isomorphism class.

]
#block[
#emph[Proof.] Fix any test deleting $x_i$. For every retained leaf $x_j$
with $j eq.not i$, its edge to $y_j$ is forced in any perfect matching.
The midpoints $y_j$ cannot be roots, since their degrees are two, not
one. They are distinct: if two coincided, choosing a deletion of a third
root would leave two retained leaves requiring the same matching vertex.
Thus the eight root and midpoint vertices are distinct.

Let $a_i$ denote the neighbour of $y_i$ other than $x_i$. It is not
another root, since a root has only its specified leaf edge. It is not
another midpoint $y_j$: when $x_i$ is deleted and $x_j$ retained, the
latter forces $x_j y_j$, leaving $y_i$ with no available partner.
Consequently every $a_i$ belongs to the five remaining vertices, which
induce a graph $F$.

After deleting $x_i$, all other leaf edges are forced and $y_i$ must be
paired with $a_i$. The remaining vertices are exactly $F - a_i$.
Restriction and extension of matchings therefore give a bijection with
perfect matchings of $F - a_i$. If a core edge could be removed while
preserving all four core tests, the same extension would preserve all
original tests after removing that edge from $G$. Thus $F$ is itself
admissible and edge-minimal for the four singleton deletions $a_i$ (not
yet assumed distinct).

The already verified five-vertex bound for four tests gives
$h\(F\)lt.eq 1$. In $G$ the eight arm vertices have degrees one or two.
Since $h\(G\)> 4$, all five core vertices have degree at least three in
$G$. At least four of them therefore have degree at most two in $F$ and
must acquire an arm neighbour. There are exactly four arms, so each of
these four vertices supports one arm, their attachment points are
distinct, and their degrees in $F$ are exactly two. The remaining core
vertex has no arm, so its degree in $F$ is at least three and at most
four. The degree sum is even, forcing that degree to be four. This
center is joined to every peripheral vertex, leaving degree one on each
peripheral vertex in the induced four-vertex subgraph; hence those four
vertices induce two disjoint edges.

This recovers the bowtie and its four arms. The edges between its
peripheral vertices define a fixed-point-free involution on the root
labels. There are precisely three perfect matchings on a four-element
labelled set, yielding the three listed signatures. A root-fixed
isomorphism must preserve the consecutive arm-to-core paths, hence this
involution; distinct signatures are inequivalent. Conversely each
signature is obtained by assigning the four leaf labels to the old
bowtie witness, giving the required properties. Permuting root labels
carries any one of the three pairings to any other. This proves the
restricted classification.~◻

]
The six new native modules prove the restriction and extension for
actual Mathlib matching subgraphs, the five-core equality, the finite
pairing count and root-fixed uniqueness, and the realization and
permutation equivalence. The principal declarations are
`LovaszMin.ThirteenArmAudit.``original_four_arm_classification`,
`ThirteenArmSignatures.pairing_count`,
`ThirteenArmRealize.every_signature_realized` and
`ThirteenArmAudit.one_unlabelled_class`. Their 18 axiom reports contain
only the standard Lean axioms or subsets thereof. No exhaustiveness
assertion is made for graphs having different marked-root or neighbour
degrees.

= A general two-unique-matching bound and a dense order-thirteen reduction
<a-general-two-unique-matching-bound-and-a-dense-order-thirteen-reduction>
For a graph $G$ on $n$ vertices, let $X$ be a finite set of distinct
singleton deletion roots. Suppose $G$ is admissible and edge-minimal for
all deletions in $X$. For each root $x$, choose one perfect matching
$M_x$ in $G - x$. Say that the root is unique if this perfect matching
is the only one.

#block[
#strong[Theorem 6.] Suppose $a, b in X$ are distinct unique roots and put
$c =\|M_a inter M_b\|$, where edges are unordered. Then
$ \|E\(G\)\|lt.eq n - 1 - c +\(\|X\|- 2\)\(c + 1\). $

]
The two unique matchings have $n - 1 - c$ distinct edges in their union.
In their symmetric difference there is one alternating path with
endpoints $a, b$ and no alternating cycle (a cycle would allow a flip
producing a different perfect matching). There are also $c$ common
edges. For each third root $r$, the native matching lemma produces a
possibly different perfect matching $N_r$ of $G - r$ having at most
$c + 1$ edges outside $B = M_a union M_b$. The existence of this
efficient replacement, rather than a bound on every originally chosen
matching, is the point of the argument.

Let $P$ be the even-length alternating path and $Q$ the matching on the
$2 c$ vertices outside it consisting of the common edges. Given an
actual third-root matching $M$, compress the components of $M union Q$
to a pairing of their boundary points on $P$, retaining the unmatched
boundary when the deleted root belongs to a component. The exact
component lemma gives two boundary points per paired component. Two
restrictions on the resulting ordered pairing follow from endpoint
uniqueness: a pair either is a consecutive step or has endpoints of the
same parity; two opposite-parity chords cannot interlace. Indeed the
forbidden configurations give two-hole or four-hole replacements with
intervening even intervals, lifting to an alternative matching for an
endpoint root. The reduced-mate surplus/descent lemma chooses a
replacement made of path steps and at most one actual spanning chord.

Lift the chosen replacement into the original graph by selecting whole
components. This gives a matching $N_r$ and a component-closed vertex
set $C$ such that the selected original matching edges agree with $M$ on
$C$, and the selected path vertices satisfy
$ \|C inter V\(P\)\|lt.eq 2 + bold(upright(1))_(r in C) . $ The off-path
contribution is at most $2 c$. Each retained selected original matching
edge uses two vertices in $C without { r }$  all other edges outside
the base are absent. Consequently
$ 2\|N_r without B\|lt.eq\|C without { r }\|lt.eq 2 c + 2 . $ The
original boundary extraction, the local parity constraints, the
single-chord replacement, the component-closed lift and this charge are
formalized without assuming any auxiliary compressed-matching hypotheses
in the final edge-bound theorem.

Every edge of $G$ lies in any chosen union $union.big_(x in X) M_x$,
since otherwise deleting the edge leaves every chosen matching intact.
Choose the efficient replacements $N_r$ for all
$r in X without { a, b }$ before applying this covering argument. Adding
these $\|X\|- 2$ replacements gives the displayed edge bound. This
argument counts actual unordered edge sets, so shared edges are
subtracted rather than double-counted.

At order thirteen, each deletion matching has six edges. If a root is
not unique, two distinct perfect matchings in its deletion graph differ
on at least one alternating cycle of length at least four, so they have
at most four edges in common. In particular at most four edges can be
forced by that root. Every edge of an edge-minimal graph is forced by at
least one root.

#block[
#strong[Theorem 7.] Let an order-thirteen graph be admissible and edge-minimal
for a set $X$ of at most four distinct singleton roots. If
$\|E\(G\)\|gt.eq 18$, then $\|X\|= 4$, precisely one root is unique, and
$\|E\(G\)\|= 18$.

]
#block[
#emph[Proof.] Write $u$ for the number of unique roots. With no unique
root, the forced-edge bound gives at most $4\|X\|lt.eq 16$ edges. If
$u = 1$ it gives at most $6 + 4\(\|X\|- 1\)lt.eq 18$, so equality at
eighteen requires four roots. Suppose $u gt.eq 2$. If some two unique
matchings share at most three edges, Theorem 6 gives
$ \|E\(G\)\|lt.eq 12 - c + 2\(c + 1\)= 14 + c lt.eq 17 . $ Otherwise
every pair of unique matchings shares at least four edges. Fix one as an
anchor. The union of all unique matchings has size at most
$6 + 2\(u - 1\)$, and each remaining root accounts for at most four
forced edges. Hence
$ \|E\(G\)\|lt.eq 6 + 2\(u - 1\)+ 4\(4 - u\)= 20 - 2 u lt.eq 16 . $ Both
cases contradict the density assumption. Thus exactly one unique root
remains and the first part of the argument gives the stated edge count
and root count.~◻

]
#block[
#strong[Theorem 8.] Let $G$ be an arbitrary finite simple graph of order
thirteen satisfying the original four admissibility and edge-minimality
requirements, with deletion sets of size at most one (possibly repeated
or empty). If $h\(G\)gt.eq 6$, then the four deletion sets are distinct
singletons, every nonroot vertex has degree at least three and every
vertex has degree between two and four. There are exactly eighteen edges
and exactly one unique deletion root. The high-degree profile is either
$ h\(G\)= 9 thin quad\|{ v : d_G\(v\)= 4 }\|= 1 thin #h(2em) upright("or") #h(2em) h\(G\)= 10 thin quad\|{ v : d_G\(v\)= 4 }\|= 0 . $

]
The original-to-root bridge uses parity to replace every test by a
singleton, and the low-degree contraction lemma together with the
already established order-eleven upper bound to eliminate low nonroots,
marked leaves and repeated-root alternatives. The resulting four
distinct roots and nine nonroots have sum of degrees at least
$4 dot.op 2 + 9 dot.op 3 = 35$, hence at least eighteen edges. The
preceding dense root theorem then implies $\|E\(G\)\|= 18$ and one
unique root. Finally edge-minimality gives the degree upper bound four
by the union of four chosen matchings. The degree sum is exactly 36, so
writing $h$ for the number of vertices of degree at least three and
$d_4$ for the number of degree-four vertices gives $26 + h + d_4 = 36$.
Since $h gt.eq 9$, the two displayed degree profiles are exhaustive.

This reduction leaves the single-unique-root case, which is excluded in
the next section. It does not classify the minimum-order
counterexamples.

The native statements are
`LovaszMin.MateEdgeCount.``two_unique_edge_bound`,
`dense13_unique_exact`, and the original graph bridge
`native_dense13_reduces`. The first uses arbitrary finite labelled graph
order, genuine distinct singleton roots, actual root-minimality and
matching uniqueness. The last accepts an arbitrary finite vertex type
and the original four size-at-most-one deletion sets, and transports
through a bijection to the finite root formulation. All final reported
proof audits use standard Lean axioms only.

= The exact upper bound at order thirteen
<sec:exact-five>
The dense reduction of the preceding section leaves a single case to
decide. We now exclude it, using a finite matching certificate over a
normalized domain rather than a census of all graphs on thirteen
vertices.

#block[
#strong[Theorem 9.] Let $G$ be a simple graph on thirteen vertices, with
four deletion sets $Z_i$ each of cardinality at most one. Suppose each
$G - Z_i$ has a perfect matching, and deletion of any edge destroys at
least one of these four matching conditions. Then $G$ has at most five
vertices of degree at least three. Equality is attained by a
nonbipartite graph.

]
#block[
#emph[Proof.] Suppose that there are at least six vertices of degree at
least three. By the dense reduction, the four deletion sets are distinct
singletons $q_0, q_1, q_2, q_3$  all nine nonroots have degree at least
three, every vertex has degree between two and four, the graph has
eighteen edges, and exactly one root test has a unique perfect matching.
Relabel the tests so that this root is $q_0$. For each $i$, let $M_i$ be
a matching of $G - q_i$, and write $F_i$ for the intersection of all
perfect matchings of $G - q_i$.

Every edge belongs to at least one $F_i$, by minimality. The unique
matching has six edges, so $\|F_0\|= 6$  each other matching has six
edges, but at least two of these may be changed by choosing an
alternative perfect matching. Hence $\|F_i\|lt.eq 4$ for $i = 1, 2, 3$.
The equality
$ 18 =\|E\(G\)\|lt.eq lr(|union.big_i F_i|) lt.eq sum_i\|F_i\|lt.eq 6 + 3 dot.op 4 = 18 $
forces saturation of every capacity, with the sets $F_i$ pairwise
disjoint. Thus every edge has exactly one forced colour $i$  no vertex
has two incident edges of one colour, and the root $q_i$ is not incident
to colour $i$.

For $i > 0$, remove the eight endpoints of $F_i$, as well as $q_i$. The
residual vertex set $S_i$ has four vertices. The remaining two matching
edges of $M_i$ are not forced; there are at least two residual perfect
matchings. Their union contains a four-cycle, since distinct perfect
matchings on four vertices have no common edge. Every edge of this cycle
belongs to a colour other than $i$. The three residual sets are
disjoint. Indeed, membership in two distinct residual sets means missing
two colours neither of which is the vertex's own root test. A nonroot
has degree at least three, so misses at most one colour. A root also
misses its own colour, so in this situation would have degree at most
one. Both contradict the degree constraints. The three four-cycles
therefore occupy twelve vertices; one vertex is left.

At a four-cycle, consecutive cycle edges have distinct colours. A
two-colour alternating four-cycle would contradict the forced status of
its edges: switching the two matching edges of one of these colours
around the four-cycle gives an alternative matching of that root
avoiding either edge, with all other matching edges unchanged. Only
three colours are available to a cycle $S_i$. Consequently exactly one
is repeated, at opposite positions, and the other two occur once. A
dihedral permutation of the cycle puts the repetition at a fixed pair of
opposite edges and fixes the order of the other colours. There are
precisely three possible canonical colour patterns per cycle. This
normalization acts on the actual vertices, not merely on an abstract
list of colours.

For clarity, the finite domain is constructed from these patterns as
follows. Label the cyclically ordered vertices in the three cycles and
then the remaining vertex. For each colour, mark the unused eligible
incidence positions (stubs): a cycle vertex cannot carry its missing
residual colour or a colour already used by a cycle edge. At the
remaining vertex the allowed positions depend on whether it is a root,
and if so which root. There are five possibilities for this central
condition. For each colour choose the root in the permitted set of
positions, requiring the four roots to be distinct and to respect the
central condition. Delete the root position from that colour's eligible
stubs. Pair the remaining stubs of every colour, and retain rows whose
union with the twelve cycle edges is a simple graph with eighteen edges.
The normalized-row lemma proves coverage of an arbitrary original
coloured graph: transport its vertex labels by the cycle normalizations,
use the actual forced mates to pair the available stubs, and invoke the
completeness of the finite pairing generator. Thus the enumeration does
not assume that an external list of candidate graphs is complete.

There are $3^3 dot.op 5 = 135$ pattern/central parameter combinations.
The verified domain has 25 nonempty root domains (19 with rows); the
remaining 110 are empty. For the rows we supply explicit matching words.
A word identifies either a perfect matching of the zero-root deletion
different from the unique matching $M_0 = F_0$, or a perfect matching of
one of the root deletions which avoids an edge of that root's asserted
forced colour. The word checker verifies the selected edges and their
endpoints, their membership in the row graph, the required coverage of
the twelve surviving vertices, and the contradiction mode. Its soundness
theorem transports the selected matching under the normalized vertex
equivalence. In the first mode we contradict uniqueness; in the second
we contradict the definition of $F_i$.

All $21 thin 824$ words are literal finite data; $20 thin 576$ are
alternative-matching words and $1 thin 248$ are forced-edge avoidance
words. The proof divides the rows among 208 finite slices, 25 branch
theorems, and an aggregate covering all 135 parameter combinations. The
Lean kernel verifies each slice using the finite checker, proves the
aggregate coverage, and applies checker soundness to the normalized row
of the hypothetical original graph. Thus the remaining dense case is
impossible.

The two-triangle windmill with four double arms of the preceding
sections has exactly five high-degree vertices and is nonbipartite. Its
original matching tests and minimality were already established. It
realizes equality in the bound.~◻

]
The native terminal theorem is `LovaszMin.DenseColour.`
`native_high_at_most_five13`  it quantifies over an arbitrary finite
vertex type of cardinality thirteen and four deletion sets of size at
most one, with genuine subgraph matchings on the complements and the
original edge-removal condition. There is no additional bipartiteness,
connectivity, distinct-root, or nonempty-deletion premise. The theorem
`exact_five_attained` proves the nonbipartite equality case. The
previous minimum-order theorem and this theorem therefore identify both
the minimum counterexample order, thirteen, and the exact maximum number
of high-degree vertices at that order, five. Neither statement is an
order-independent bound. The three previously exhibited nonisomorphic
witnesses give a lower bound on the number of isomorphism classes at this stage. The complete classification is proved next.

The source block proving the upper bound contains 248 new modules, with
four already verified matching-word semantics prerequisites. The public
proof chain of 1186 modules is pinned to Lean 4.35.0 and Mathlib
56a0058. Independent audit checks the native terminal signatures and the
soundness and coverage bridges using only the standard Lean axioms. The
kernel proof does not invoke an external solver or trust an external
matching search.

= All minimum-order counterexamples
<sec:three-exact>
We now strengthen the lower bound of three nonisomorphic witnesses to a
complete classification of the minimum-order graphs.

#block[
#strong[Theorem 10.] Let $G$ have thirteen vertices and be admissible and
edge-minimal for four prescribed deletion sets of size at most one. If
$h\(G\)> 4$, then $G$ is isomorphic to exactly one of the following
three graphs: the four-arm bowtie, the aligned split-center graph, or
the crossed split-center graph described below. Moreover an isomorphism
to that graph carries the four prescribed deletion sets to its specified
singleton roots, up to a permutation of the four indices. All three
graphs satisfy the original nonbipartite counterexample conditions. In
particular the three previously exhibited nonisomorphic graphs are
exactly the three graph-isomorphism classes of minimum-order
counterexamples.

]
#block[
#emph[Proof.] By Theorem 9, $h\(G\)= 5$. The order is odd,
so parity makes every prescribed deletion a singleton, though repetition
of the resulting roots is not assumed away. Denote the four indexed
roots by $q$. We use the same clean degree-two contraction as in the
earlier lower-order exclusions, now recording its exact effect on
equality.

#emph[Descent and loss-one types.] At each of the orders $13,11,9,7$,
a graph attaining the respective sharp count $5,4,3,2$ has a
low-degree nonroot: otherwise its number of high-degree vertices is at
least the order minus four, larger than the sharp count. Each nonroot is
covered in every witness matching and has positive degree. If a nonroot
is a leaf, the earlier unmarked-leaf lemma forces an isolated edge with
two nonroot endpoints. Removing this edge preserves admissibility,
minimality and the high-degree count, contradicting the sharp upper
bound two vertices below. Hence a low nonroot $u$ has degree two, and
its two neighbours $a,b$ form the clean contraction configuration. In
the reduced graph remove $u$, identify $a,b$ to a representative, and
project the root labels. The verified contraction preserves the matching
tests and minimality; external degrees are unchanged and the
representative degree is $d\(a\)+ d\(b\)- 2$. The high-degree count can
drop by at most one. The sharp upper bound at the smaller order implies
that it drops by exactly one.

The degree caps are four at an arbitrary vertex and three at a root,
including after contraction. Consequently there are exactly two
possibilities for a loss of one high vertex. If just one of $a,b$ is
high, the degrees must be $3,1$, and the leaf is marked; an unmarked
leaf would belong to an isolated pair. Their contracted representative
is a marked vertex of degree two. If both are high, they must both have
degree three, since their fused degree is at most four. Neither endpoint
is marked, since the representative of degree four cannot be marked. The
representative is then an unmarked vertex of degree four. Two nonhigh
endpoints cannot cause a loss of one. These are the arm and split types,
respectively.

#emph[A resource invariant and the order-five seed.] Define
$ rho\(G,q\)=\#{ v : d\(v\)= 4 } +\#{ v : d\(v\)= 2,med v in { q_1,q_2,q_3,q_4 } } . $
Repeated roots, if present, are counted as a set, not multiple times.
None of the three affected vertices $u,a,b$ contributes to this
resource before a loss-one contraction; the representative contributes
one afterward. All other marked statuses and degrees are unchanged. Thus
$rho$ increases by exactly one at every descent. Following the four
actual contractions gives an order-five graph $K$ with one high-degree
vertex and $rho\(K,q'\)= rho\(G,q\)+ 4 gt.eq 4$.

The high vertex has degree three or four. If it has degree three, all
four other vertices must account for the resources, and hence all have
degree two. The degree sum would be eleven, impossible by the handshake
lemma. The high vertex therefore has degree four and is adjacent to all
others. If one of its four neighbours had degree one, the resource bound
would require the other three neighbours to have degree two. Again the
degree sum would be eleven. Thus the four outer vertices have degree
two. Their mutual edges form a perfect matching on those four vertices,
so $K$ is a bowtie.

The center is unmarked by the root degree cap. For each outer vertex
$x$, let $y$ be its partner on the peripheral matching. The edge from
the center to $y$ is necessary for some deletion test. In a witness
matching containing that edge, $x$ must be deleted, since otherwise both
of its neighbours are already matched. Thus every outer vertex is one of
the four singleton roots. The roots are distinct and the seed is the
bowtie with its four outer vertices marked.

#emph[Reverse growth.] The inverse of an arm contraction attaches a
length-two arm to a marked degree-two vertex and moves its root to the
new leaf. The old marked vertex becomes unmarked of degree three. In the
bowtie-growth model the only marked vertices of degree two are
unextended outer vertices. This operation can therefore be performed
only once at each such outer vertex, never at a center or a previously
extended tip. The inverse of a split contraction replaces an unmarked
degree-four vertex by a three-vertex path. The two former endpoints of
that path have degree three after distributing the four old external
neighbours between them, two apiece. In the model the only degree-four
vertex is the unsplit center; no arm creates another one. Thus this
operation can be performed at most once.

These are inverses of the actual contractions, not merely possible
constructions with the correct degree sequence. The native realization
tracks an injective location of each active slot, covers every graph
vertex, identifies every actual edge with a model edge, and records each
degree and root. The slots consist of the center (or its three-vertex
replacement), the four paired outer vertices, and two additional slots
for each extended arm. The two inverse lemmas lift this exact
realization through either orientation of each contraction. Inductively
reversing the four descents proves the following expression for the
number of vertices:
$ 13 = 5 + 2 a + 2 s,#h(2em) 0 lt.eq a lt.eq 4,quad s in { 0,1 }, $
where $a$ is the number of extended arms and $s$ is the center-split
indicator. Hence the parameters are $\(a,s\)=\(4,0\)$ or $\(3,1\)$.
In the latter case the two split centers have two outer neighbours each,
by their verified degree-three condition.

#emph[Symmetry.] Label the four outer vertices $0,1,2,3$ so that
their peripheral pairing is ${ 0,1 },{ 2,3 }$. With no split all four
are extended and this gives one type. In the split case there is a
unique unextended outer vertex; put it at $0$. The side containing $0$
is either its original paired side ${ 0,1 }$, or a crossed side
${ 0,2 }$ after interchanging $2,3$. The two split-center endpoints
may be interchanged. Thus all configurations reduce to exactly these
three standard parameters:
$ upright("type") & upright("extended outer vertices") & upright("outer vertices on first split side")\
0 & 0,1,2,3 & upright("no split")\
1 & 1,2,3 & 0,1\
2 & 1,2,3 & 0,2 $ The typed slot equivalence induces an actual graph
isomorphism and a permutation of the four root indices. The standard
types are matched to the three explicit prior witnesses, which are
native pairwise nonisomorphic and admissible, edge-minimal, nonbipartite
with five high-degree vertices. The unsplit graph has maximum degree
four; both split forms have maximum degree three. The aligned split
contains triangles and the crossed split is triangle-free (and contains
an odd cycle). These invariants separate the three types. Finally the
previously proved minimum order is thirteen, so this classifies all
minimum-order counterexamples.~◻

]
The final native statements are `LovaszMin.ExactFiveGrowth.`
`native_original_exact_three` and
`three_classes_of_minimum_counterexamples`. The former is stronger than
a statement with distinct singleton roots assumed: it accepts arbitrary
finite vertex types of order thirteen, all four size-at-most-one
deletion sets, the genuine Mathlib subgraph matching conditions, and the
original edge-minimality implication. It returns an isomorphism to one
of the three native witnesses with the images of each prescribed
deletion set given by the permuted reference roots, and uniqueness of
the graph type even without requiring marked-root preservation in a
competing isomorphism. The latter provides existence of every class,
uniqueness for every native counterexample, pairwise nonisomorphism and
the minimum-order statement. The proof uses nineteen new modules
(including the independent final import), with 83 standard-axiom
reports, 17 in the fresh audit and five negative controls. The only
newly kernel-decided finite identities concern the Boolean arm and side
flags, not enumeration of thirteen-vertex graphs. This is a count of
graph-isomorphism classes with root permutation allowed, not a count
with all four indices fixed.

== Keeping the four deletion indices fixed
<keeping-the-four-deletion-indices-fixed>
When the deletion tests are regarded as ordered data, two instances
$\(G,\(Z_i\)_(i = 0)^3\)$ and $\(G',\(Z'_i\)_(i = 0)^3\)$ are
isomorphic only if some graph isomorphism $f : G arrow.r G'$ satisfies
$f\[Z_i\]= Z'_i$ for every $i$. Permuting the four tests is no longer an
allowed equivalence. The preceding classification makes this finer count
possible.

#block[
#strong[Theorem 11.] There are exactly 39 isomorphism classes of native
minimum-order counterexamples when all four deletion indices are kept
fixed. The three underlying graph types in Theorem 10
contribute respectively $3,12,24$ classes.

]
#block[
#emph[Proof.] Each graph type has four distinct singleton roots, by the
actual classification. Fix a representative of each type with its
unordered set of roots. Every ordering of these roots gives a valid
ordered instance, because permuting the tests changes neither
admissibility nor minimality. There are $4 ! = 24$ orderings.

For one representative, let $B lt.eq S_4$ be the group of root
permutations induced by graph automorphisms carrying the root set to
itself. Two orderings of this representative are equivalent exactly when
they differ by such an induced permutation. In particular the orbit size
is $\|B\|$: the action on the set of complete orderings is free, since a
permutation fixing every position in an ordering fixes all four roots.
Thus the number of classes of this type equals the index $24\/\|B\|$.
The corresponding formal construction uses right cosets of the induced
subgroup in the symmetric group, so this conclusion is independent of
any convention for writing the composition of permutations.

We determine the induced subgroups directly from the three
configurations. The outer vertex of an extended arm is recoverable from
the root leaf by following its unique neighbour, then that neighbour's
other neighbour. For the unextended root the outer vertex is the root
itself; it has degree two rather than degree one. Therefore a
root-set-preserving automorphism induces an outer permutation. It
preserves the peripheral pairing, which is identified by actual edges
between outer vertices. If the center is split, it also preserves the
unordered partition of the outer vertices into its two sides; two outer
vertices are on the same side exactly when they have a common nonouter
neighbour. Conversely, an outer permutation preserving the pairing, the
extended-arm flags, and (in the split case) the unordered side partition
extends to an automorphism of the active-slot graph: transport each arm
with its outer vertex and interchange the two split centers if the sides
are interchanged. The middle slot of the split center is fixed. Thus
these conditions describe the induced root action exactly, not merely a
subgroup of allowed permutations.

For the unsplit four-arm bowtie, the peripheral pairing is the only
restriction. Its two pairs can be interchanged, and the members of
either pair can independently be interchanged. The induced group
therefore has order $2 dot.op 2 dot.op 2 = 8$.

For the aligned split, the unique unextended outer vertex $0$ must be
fixed, as must its partner $1$. The side partition is
${ { 0,1 },{ 2,3 } }$  interchanging $2,3$ is allowed and realizes
the only nonidentity induced permutation. The group has order two.

For the crossed split, the same argument fixes $0$ and $1$. In the side
partition ${ { 0,2 },{ 1,3 } }$, preserving the side containing $0$
then forces $2$ fixed, and hence $3$ fixed. The group is trivial.
Finally, distinct graph types cannot become equivalent by imposing the
extra ordered-root condition, since they are already nonisomorphic as
plain graphs. We obtain the table
$ upright("graph type") & \|B\| & upright("ordered classes")\
upright("four-arm bowtie") & 8 & 3\
upright("aligned split") & 2 & 12\
upright("crossed split") & 1 & 24\
upright("total") &  & 39 $ as claimed.~◻

]
The native definition of `NativeOrdered` retains the original four
indexed deletion sets, their size bounds, four native matching
witnesses, edge minimality, nonbipartiteness and the high-degree
condition. Its setoid uses precisely a native graph isomorphism carrying
each indexed deletion set to the same indexed set. There is no initial
assumption that the deletion sets are distinct singletons. The native
theorem `LovaszMin.OrderedRoot.native_ordered_cover` accepts an
arbitrary finite vertex type of order thirteen and transports the actual
four deletion sets to an ordered representative. The theorem
`orderedNativeEquiv` identifies the native quotient with the disjoint
union, over the three graph types, of the three respective coset
quotients. The final theorem `exact_ordered_minimum_classes` gives
$mono("Nat.card OrderedNativeQuotient") = 39$ together with the original
minimum order thirteen. All representatives are witnessed; the map is
proved both injective and surjective with respect to the native
isomorphism relation. Six additional modules give 37 standard-axiom
reports or subsets thereof, including 13 in the independent import. This
is a count of rooted graph-isomorphism classes with the four test
indices fixed, not a count of labelled graphs on thirteen named vertices
or a count of graph construction histories.

= Formal statements and scope
<formal-statements-and-scope>
The native statements express a perfect matching of $G - Z_i$ as a
matching subgraph of the original Mathlib `SimpleGraph`, with vertex set
exactly the complement of $Z_i$. Edge minimality quantifies over each
adjacent pair and the graph after its edge removal. The conclusion uses
the cardinality of the actual degree filter, not an encoded proxy.

The principal declarations, under the namespace `LovaszMin`, are

- `matching_smaller_count`, `matching_seven_count`\;

- `BasisCatalog.``original_basis_full_catalog`\;

- `FourQualification.``original_t4_exists_thirteen`\;

- `FourNineUnionNativeAudit.` \
  `original_t4_excludes_through_ten_by_union`\;

- `SevenStrongAudit.original_order_five`, \
  `SevenStrongAudit.original_order_seven`, \
  `SevenStrongAudit.original_order_nine`\;

- `ElevenFinal.` \ `original_t4_excludes_through_twelve`\;

- `ElevenFinal.minimum_counterexample_order`\;

- `SharpWindmillCandidate.max_five`, `max_seven`, \ `max_nine`,
  `max_eleven`, `f13_at_least_five`\;

- `ThirteenDistinctCandidate.` \
  `at_least_three_minimal_counterexamples`.

The nine-vertex certificate includes negative controls rejecting an
identical alternative matching and a self-loop as an edge witness. The
independent eleven-vertex import checks the exact original theorem, the
minimum order, the literal certificate counts, and six negative
controls: incorrect pair index, incorrect closure transition, empty
alternative mate, flipped column bit, empty residual cases, and an
uncovered compatible row. The final proof uses only the standard axioms
of Lean and Mathlib, not a solver certificate trusted as an axiom. A
separate import verifies the sharp witnesses and the three
nonisomorphism claims using the native graph isomorphism relation; its
checks include incorrect root, nonedge, nonleaf, truncated cover,
triangle assertion and high-degree count controls. Exact source, pin,
build order and native verification receipts accompany the formal
development. The minimum counterexample orders for three and four
deletion requirements are therefore seven and thirteen, respectively.

#bibliography(("references.bib"))
