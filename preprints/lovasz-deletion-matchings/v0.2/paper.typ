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
  margin: (x: 1.25in, y: 1.25in),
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
  date: [29 December 2026, version 0.2],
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
requirements is exactly thirteen. At that order we exhibit at least
three pairwise nonisomorphic counterexamples, and at orders five, seven,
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
deletion roots. The result establishes at least three minimum-order
counterexamples, not a complete classification of those counterexamples.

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
