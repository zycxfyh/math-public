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
  title: [Sharp degree bounds and tree structure for bipartite
singleton-deletion perfect matchings],
  date: [29 December 2026, version 0.1],
  abstract-title: [Abstract],
  abstract: [Let $G$ be a finite simple bipartite graph on $n$ vertices,
minimal under edge deletion subject to the existence of a perfect
matching after each of $t$ prescribed vertex deletions of size at most
one. We determine the greatest possible number of vertices of degree at
least three for every $n gt.eq 0$ and $t gt.eq 1$. It is zero when $n$
is even, and $min {\(t - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ }$
when $n$ is odd. We also obtain the sharp bound in terms of the number
of distinct deletion roots. For odd order, the structure is the single
subdivision of a tree whose leaves are among the prescribed roots,
together with isolated matching edges. For nonempty singleton-root
families we also characterize the bipartite bases under the original
three generation operations and show that the sharp maximum basis order
for $d$ distinct roots is $4 d - 5$ when $d gt.eq 2$, with equality
exactly for subdivisions of cubic trees whose leaves are the roots. The
structural and extremal results use actual graph and perfect-matching
semantics and are formally verified in Lean.

],
  pagenumbering: "1",
  cols: 1,
  doc,
)


= Introduction and precise scope
<introduction-and-precise-scope>
Let $G$ be a finite simple graph. Given $t gt.eq 1$ sets
$Z_1\,dots.h\,Z_t subset.eq V\(G\)$ with $\|Z_i\|lt.eq 1$, call $G$
admissible if $G - Z_i$ has a perfect matching for every $i$. It is
edge-minimal for these requirements if, for every $e in E\(G\)$, there
is an $i$ for which $\(G - e\)- Z_i$ has no perfect matching.
Equivalently, every edge lies in every perfect matching of at least one
deletion graph. Let
$ h\(G\)=\|{ v in V\(G\): d_G\(v\)gt.eq 3 }\|\,#h(2em) x_(+) = max { x\,0 } . $
The deletion sets need not be distinct and may be empty. We do not
assume connectivity. The graph on no vertices has a perfect matching
consisting of no edges.

Lovász #cite(<lovasz>) established a finite-basis theorem for bipartite graphs
under prescribed vertex-deletion matching requirements and a general
bound $h\(G\)lt.eq r^3 binom(t, 3)$ when the deletion sets have size at
most $r$\; Lovász and Plummer #cite(<matching>) restated the bound in Theorem
4.2.12 and conjectured its extension to nonbipartite graphs. Xiaoling He
#cite(<he>) recently proved the general finite-basis conjecture and disproved
that nonbipartite bound, already for three singleton deletions. We
restrict to the bipartite case and $r = 1$. Our result refines the
general bound by an exact formula linear in the number of prescribed
roots, and takes the order into account. It does not assert the
conjectured nonbipartite bound.

#block[
#strong[Theorem 1] (Exact all-order bound). #emph[For every $n gt.eq 0$
and $t gt.eq 1$, among all bipartite admissible edge-minimal graphs of
order $n$ and all lists of $t$ deletions of size at most one, the
maximum possible value of $h\(G\)$ is
$ H\(n\,t\)= cases(delim: "{", 0\, & n upright(" even")\,, min {\(t - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ }\, & n upright(" odd") .) $]

] <thm:sharp>
#block[
#strong[Theorem 2] (Fixed number of distinct roots). #emph[Suppose
$n = 2 q - 1$ is odd, $q gt.eq 1$, and $1 lt.eq d lt.eq q$. Among
bipartite admissible edge-minimal graphs of order $n$ with exactly $d$
distinct singleton deletion roots, the maximum is
$ min {\(d - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ } . $ For a
prescribed list length $t$, the feasible range is
$1 lt.eq d lt.eq min\(t\,q\)$, and the same maximum is attained in that
range by repeating roots as needed.]

] <thm:distinct>
The structural reason is a reduction to a tree. In particular, the two
bounds in the formula arise from the number of labelled leaves and the
size of a tree whose branching vertices have degree at least three. We
prove this reduction using an actual reference matching and alternating
paths, not by enumeration at finite orders.

= Parity and the reference matching
<parity-and-the-reference-matching>
For even $n$, every $G - Z_i$ has even order, so $Z_i$ must be empty.
Fix a perfect matching of $G$. Its edge set alone is a spanning graph
that satisfies the same requirements; edge-minimality implies it is all
of $E\(G\)$. Thus every nonempty component is an isolated edge and
$h\(G\)= 0$.

For odd $n$, every $Z_i$ is a singleton. Write $X = union.big_i Z_i$ and
choose $r in X$. Fix a perfect matching $M_0$ of $G - r$, and write the
bipartition as $\(A\,B\)$ with $r in A$. The matching $M_0$ gives
$ \|A\|=\|B\|+ 1\,#h(2em) X subset.eq A . $ Indeed, deleting a root from
$B$ instead would leave parts whose sizes differ by two, precluding a
perfect matching. In particular, $\|A\|= q$ when $n = 2 q - 1$, and
$d =\|X\|lt.eq q$.

For each $v in A without { r }$, denote its unique partner under $M_0$
by $b_v in B$. This identifies $B$ bijectively with $A without { r }$.
Define a directed graph $D$ on $A$ with arc $u arrow.r v$ if
$v eq.not r$, $u eq.not v$, and $u b_v in E\(G\)$. Every other edge
besides the reference matching is represented by exactly one such arc;
the arc relation is loopless and there are no arcs into $r$.

#block[
#strong[Lemma 3] (Reachability and matching changes). #emph[For
$s in A$, the graph $G - s$ has a perfect matching if and only if there
is a directed path in $D$ from $r$ to $s$, allowing a path of length
zero.]

] <lem:path>
#block[
#emph[Proof.] If $M_s$ is a perfect matching of $G - s$, it determines a
bijection $f : A without { s } arrow.r A without { r }$ by letting
$f\(u\)= v$ when $u$ is matched to $b_v$. For every $u$ in the domain,
either $f\(u\)= u$ or there is an arc $u arrow.r f\(u\)$. If $s = r$,
use the path of length zero. Otherwise start at $r$ and repeatedly apply
$f$ as long as it is defined. No vertex can repeat on this sequence: $r$
is not in the image, and if a later repetition occurred, injectivity of
$f$ would give an earlier repetition by comparing the two predecessors.
In particular there is no fixed step. Finiteness then forces the process
to reach the only excluded domain element $s$. This is a path from $r$
to $s$ in $D$.

Conversely, take a simple directed path
$r = u_0\,u_1\,dots.h\,u_ell = s$. Replace, for $1 lt.eq j lt.eq ell$,
the reference edges $u_j b_(u_j)$ by $u_(j - 1) b_(u_j)$. All $B$
vertices and all $A$ vertices other than $s$ are now matched exactly
once. Thus the resulting edges are precisely a perfect matching of
$G - s$.~◻

]
= An exact tree representation
<an-exact-tree-representation>
For a finite tree $T$, let $S\(T\)$ denote the graph obtained by
subdividing each edge once, introducing a different new vertex for each
edge.

#block[
#strong[Theorem 4] (Tree structure). #emph[Suppose $G$ is bipartite, has
odd order, and is admissible and edge-minimal for a nonempty list of
singleton deletion roots $X$. Then $G$ is the disjoint union of $S\(T\)$
for a finite tree $T$ and some isolated edges. Every root lies in the
original vertex set of $T$. If $T$ has at least two vertices, all of its
leaves belong to $X$\; if it is a singleton, $X$ is precisely that
vertex.]

] <thm:tree>
#block[
#emph[Proof.] Let $A_0$ be the set of vertices of $D$ reachable from
$r$. It contains all deletion roots by Lemma 3. For each
$v in A_0 without { r }$ choose a predecessor $p\(v\)$ on a shortest
directed path from $r$ to $v$. Its distance from $r$ is one less than
that of $v$. The chosen arcs therefore give an outward tree: every
nonroot vertex has one parent, repeated parents reach $r$ by strict
decrease of the distance, and the underlying undirected graph, denoted
$T$, is connected with $\|A_0\|- 1$ edges.

Consider the spanning subgraph of $G$ containing all reference matching
edges and the edges corresponding to the chosen tree arcs. Each deletion
root is reachable by a tree path; the path-matching construction in
Lemma 3 supplies every required perfect matching using only this
subgraph. Edge-minimality of $G$ implies this subgraph equals $G$. In
particular the original directed graph has no arcs beyond the chosen
tree arcs, even outside $A_0$. Each $v in A without A_0$ hence
contributes the isolated edge $v b_v$.

Each tree arc $u arrow.r v$ corresponds in $G$ to the two-edge path
$u\,b_v\,v$, and each nonroot $v$ of $T$ has exactly one incoming arc.
The active component is therefore $S\(T\)$. If a nonroot leaf of the
directed tree were not a deletion root, removing its incoming arc would
preserve every directed path to the required roots, and hence every
matching requirement, contradicting edge-minimality. All such leaves are
marked. The initial vertex $r$ is also a deletion root; if it is an
undirected leaf, it too is marked. If the tree is a singleton, it
contains all roots, so they coincide.~◻

]
The converse is useful for building witnesses and can be checked
directly. Let $T$ be any finite tree, and choose a nonempty set $X$ of
original vertices containing every leaf of $T$ (for the singleton tree,
choose that vertex). For any $s in X$, root the tree at $s$ and match
the subdivision vertex of each edge to its child endpoint. This is a
perfect matching of $S\(T\)- s$. It is unique because any two distinct
perfect matchings have a nonempty union of alternating cycles in their
symmetric difference, and the graph is a forest. Every edge of $T$
splits it into two parts, each containing a leaf of the original tree
and hence a deletion root. According to which side contains the deleted
root, the matching uses one or the other of the two halves of the
subdivided edge. Each half-edge is thus forced by a test. Isolated $K_2$
components are matched and forced under every test. Hence these expanded
trees give admissible edge-minimal graphs.

= Upper bounds
<upper-bounds>
Only original vertices of $T$ can have degree at least three in $G$\;
their degrees in $G$ equal their degrees in $T$. All subdivision
vertices have degree two and isolated matching edges have degree one at
their endpoints. If $T$ has one vertex, then $h\(G\)= 0$. For a
nontrivial $T$, write $L$ for its leaf count. The degree sum in a tree
gives $ sum_(v in V\(T\)\
d_T\(v\)gt.eq 2)\(d_T\(v\)- 2\)= L - 2 . $ Each vertex of degree at
least three contributes at least one. Since every leaf is a deletion
root, $L lt.eq d$. Thus $h\(G\)lt.eq d - 2$ for a nontrivial tree. If
$h\(G\)> 0$, this identity also gives $L gt.eq h\(G\)+ 2$. Since leaves
and high-degree vertices are disjoint,
$ \|V\(T\)\|gt.eq L + h\(G\)gt.eq 2 h\(G\)+ 2 . $ It follows that
$ n gt.eq\|V\(S\(T\)\)\|= 2\|V\(T\)\|- 1 gt.eq 4 h\(G\)+ 3 . $ Combining
the inequalities, with the zero case understood separately, gives
$ h\(G\)lt.eq min {\(d - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ } lt.eq min {\(t - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ } . $
This argument is independent of the number of repeated tests. With the
parity argument it proves the required upper bounds.

= Sharpness at every feasible order
<sharpness-at-every-feasible-order>
For every $q gt.eq 1$ and $1 lt.eq d lt.eq q$, put $n = 2 q - 1$ and
$ h = min {\(d - 2\)_(+)\,⌊\(n - 3\)_(+)\/4 ⌋ } . $ We
construct a tree $T$ with exactly $h$ high-degree vertices and a set of
exactly $d$ distinct marked original vertices containing all leaves,
with $\|V\(T\)\|lt.eq q$.

If $h = 0$, take a path on $d$ vertices, allowing a singleton path, and
mark all its vertices. If $h > 0$, start with the tree consisting of one
distinguished leaf attached to the root of a full binary rooted tree
with $h$ internal vertices. Such a full binary tree can be obtained by
starting with one leaf and repeatedly replacing a leaf by a vertex with
two children. There are $h + 1$ leaves in the binary part; the extra
distinguished leaf gives $h + 2$ undirected leaves in $T$. The $h$
binary internal vertices have degree three in $T$ and no other vertex is
high. The tree has $2 h + 2$ vertices. Mark its $h + 2$ leaves. If more
marked vertices are required, first mark additional existing internal
vertices, and then, if necessary, subdivide edges of $T$ with new marked
degree-two vertices. These operations do not alter its high-degree count
or remove any marked leaf. The resulting tree has $max { 2 h + 2\,d }$
vertices, at most $q$ by the chosen bound on $h$ and by $d lt.eq q$.

In both cases let $G$ consist of $S\(T\)$ and $q -\|V\(T\)\|$ isolated
edges. It has order
$ \(2\|V\(T\)\|- 1\)+ 2\(q -\|V\(T\)\|\)= 2 q - 1 = n . $ Using the $d$
marked singleton deletions, the converse construction following Theorem
4 proves admissibility and edge-minimality; $h\(G\)= h$.
Repeating any one of the tests gives any prescribed list length
$t gt.eq d$. Thus Theorem 2 is attained throughout the
feasible range.

For the odd-order case of Theorem 1, take $d = min\(t\,q\)$ and
use the preceding construction. Since
$⌊\(n - 3\)_(+)\/4 ⌋ = ⌊\(q - 2\)_(+)\/2 ⌋ lt.eq\(q - 2\)_(+)$,
replacing $t$ by $min\(t\,q\)$ in the outer minimum does not change its
value. For even $n$, the disjoint union of $n\/2$ isolated edges with
$t$ empty deletion tests gives $h = 0$. This includes $n = 0$.

= Bipartite bases
<bipartite-bases>
Consider now a nonempty indexed family of singleton roots, and put $X$
equal to its set of distinct roots. The three generation operations are
edge addition, insertion of two new unmarked vertices into an edge, and
addition of an isolated edge, with the roots carried pointwise. A basis
is admissible and admits no strictly smaller admissible predecessor
under a nonempty chain of these operations. This is different from
edge-minimality alone.

#block[
#strong[Theorem 5] (Classification and sharp order). #emph[A bipartite
basis is precisely the single subdivision $S\(T\)$ of a finite tree $T$
with the roots on its old vertices, every leaf marked, and every
unmarked old vertex of degree at least three. There are no extra
isolated matching edges. For $d =\|X\|= 1$ the largest basis has order
one; for $d gt.eq 2$ the largest order is $4 d - 5$, and equality holds
exactly when the marked vertices of $T$ have degree one and all unmarked
vertices have degree three.]

]
Indeed a basis must first be edge-minimal. The preceding structure
theorem removes isolated matching components; an isolated matching edge
is removable by the third inverse operation. An unmarked vertex of
degree two in $T$ gives a path of length four in $S\(T\)$ whose
reduction by two vertices is admissible. A leaf cannot be unmarked.
Conversely, for a tree satisfying these restrictions, deletion of an
edge destroys an admissibility requirement by the unique-matching
argument above. Reversing a subdivision would require two consecutive
unmarked vertices of degree two, which are impossible since the only
unmarked vertices of degree two are the new subdivision vertices, and
they are independent. There is no isolated edge to remove. Every forward
operation preserves admissibility: in a matching a subdivided edge is
replaced by the two end edges if used, and otherwise its two new
vertices are paired together. Isolated edges are matched to themselves,
and added edges do not destroy a matching. Hence an admissible
predecessor chain would have an admissible penultimate graph and a last
inverse operation, all of which have been excluded. A predecessor of a
bipartite graph under these operations is bipartite, since the inverse
subdivision replaces an odd path by an edge between opposite colours.
This establishes the classification even with the original unrestricted
predecessor relation.

Let $u$ be the number of unmarked old vertices. The tree degree sum
gives $3 u + d lt.eq 2\(u + d - 1\)$ when $d gt.eq 2$, so
$u lt.eq d - 2$ and $\|V\(S\(T\)\)\|= 2\(d + u\)- 1 lt.eq 4 d - 5$.
Equality holds precisely when all the degree inequalities are
equalities. A cubic tree with $d$ leaves exists for every $d gt.eq 2$:
begin with a single edge and repeatedly subdivide an edge and attach a
new leaf to that subdivision vertex. Mark the leaves to attain the
bound. For $d = 1$, any tree with two or more vertices has at least two
leaves, a contradiction, so the singleton tree is the only possibility.
These are the familiar leaf-marked tree shapes; we do not assert an
enumeration of their isomorphism classes.

= Formal statements
<formal-statements>
The native development uses Mathlib finite simple graphs and matching
subgraphs. A perfect matching after deleting $Z_i$ is an actual subgraph
with vertex set exactly the complement of $Z_i$ and satisfying
`IsMatching`\; edge-minimality quantifies over every adjacent pair and
the native graph after deleting that edge. The high-degree count is the
cardinality of the actual filter of vertices with native degree at least
three.

The structure theorem constructs an `OriginalTree` record containing a
bipartition, the reference root, the reference matching equivalence, an
equality between the original graph and the graph selected by the
directed tree arcs, reachability of all roots and the marked-leaf
property. The underlying active tree has a genuine Mathlib `IsTree`
proof. The sharp lower witness is constructed by a ranked-parent family,
whose expansion is admissible and edge-minimal. Native cardinality and
parity lemmas transport the result back to arbitrary finite vertex types
and deletion lists; no finite-order search is used.

The principal declarations under namespace `LovaszMin` are

- `BipartiteStructure.original_tree`\;

- `BipartiteNativeTree.activeTree_isTree`\;

- `BipartiteUpper.singleton_bipartite_high_bound`\;

- `BipartiteParity.bipartite_r1_high_bound`\;

- `BipartiteSharp.sharp_distinct_roots`\;

- `BipartiteFinal.all_order_sharp`\;

- `BipartiteBasis.bipartite_basis_iff_greg`\;

- `BipartiteBasis.basis_order_sharp`\;

- `BipartiteBasis.maximum_iff_cubic_greg`\;

- `BipartiteBasis.basis_restricted_bipartite`.

The last theorem states that the set of possible high-degree counts for
every $n$ and $t > 0$ has the displayed greatest element, not just an
upper bound. The predecessor theorem for distinct roots asserts
existence with an injective root map for each $1 lt.eq d lt.eq q$.
Natural-number subtraction in those statements is truncated, as
reflected by the positive parts above.

The independent imports check both the native structure and the exact
all-order conclusion. The controls include invalid reachability,
incoming arc at the reference root, and false high-degree claims at
orders nine and thirteen, for even-order graphs, and for a single test.
Only the ordinary Lean axioms of propositional extensionality, choice
and quotient soundness are used. Source, exact pins, dependency order
and verification receipts accompany the proof.

#bibliography(("references.bib"))
