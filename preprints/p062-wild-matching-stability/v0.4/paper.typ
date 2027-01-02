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
  title: [Wild-matching Ramsey stability: density, feedback vertices and
rooted extensions],
  date: [2 January 2027, version 0.4],
  abstract-title: [Abstract],
  abstract: [For a fixed nonbipartite graph that remains connected after
deletion of any matching, we prove that the logarithmic ratio of its
wild-matching and ordinary multicolour Ramsey numbers converges to one
in natural density as the number of colours increases. If deleting one
vertex of the target leaves a forest, the convergence is pointwise, with
defect $O_H\(log k\/k\)$. This does not require the feedback vertex to
be universal. We give an explicit six-vertex example of this
distinction. A separate finite comparison bounds the ordinary Ramsey
number of targets assembled by successive attachments at a single old
vertex, without increasing the number of colours. We further prove
pointwise stability for leaf extensions and universal-role amalgamations
of stable exponentially growing seeds, under exact attachment
conditions. This includes the paw, which is not matching-immune, and a
ten-vertex chain of diamonds with no one-vertex deletion leaving a
forest. Additive composition of local deletion budgets gives a smaller same-colour factor for successive extensions. A polynomial ordinary-Ramsey comparison between two containing graph copies transfers pointwise stability to intermediate targets, including a nine-vertex mixed-block graph outside two earlier sufficient classes. We extend pointwise stability to every nonbipartite matching-immune target with a nonempty independent feedback set and a forest complement of at least two vertices, by a polynomial ordinary-Ramsey recurrence via common neighbourhoods. This includes all $K_(s\,2\,1)$, $s gt.eq 2$, which have no single feedback vertex. These results are formally verified in Lean.

],
  pagenumbering: "1",
  cols: 1,
  doc,
)


= Definitions and results
<definitions-and-results>
For a fixed finite simple graph $H$, let $R_H\(k\)$ be the least $n$ for
which every $k$-edge-colouring of $K_n$ contains a monochromatic copy of
$H$. Let $W_H\(k\)$ be the corresponding least $n$ when the edges of a
maximum matching of $K_n$ are wild: each wild edge can be used by any of
the $k$ colours. Copies throughout are injective edge-preserving maps,
not necessarily induced. The choice of maximum matching does not affect
the threshold, since all maximum matchings of a complete graph of given
order are equivalent under permutations of its vertices.

Call $H$ matching-immune if deleting any matching of $H$ leaves it
connected. Equivalently, no nontrivial partition of $V\(H\)$ has its
crossing edges forming a matching. Indeed, such a partition is
disconnected by deletion of its crossing edges; conversely the vertex
set of a component after deleting a matching gives such a partition if
the resulting graph is disconnected. The empty matching is allowed, so
matching immunity includes connectivity.

Crawford, Dawkins, Heath, Henderschedt and Schwieder #cite(<crawford>),
Conjecture 2.2, ask whether $W_H\(k\)= R_H\(k\)^(1 + o\(1\))$ for fixed
connected targets other than $P_2\,P_3\,P_4$. They prove the conjecture
for graphs with polynomial Ramsey growth and introduce matching-immune
graphs in Section 6. Jung #cite(<jung>) subsequently reports the pointwise
conclusion for $K_3$ by a multicolour extension of the two-colour
blow-up construction. We consider a broader class of nonbipartite
matching-immune graphs. Put
$ delta_H\(k\)= 1 - frac(log W_H\(k\), log R_H\(k\)) #h(2em)\(k gt.eq 2\). $
Here and below logarithms are natural.

#block[
#strong[Theorem 1] (Density-one stability). #emph[For every finite
nonbipartite matching-immune graph $H$, every real $epsilon > 0$, and
every integer $N gt.eq 1$,
$ epsilon #scale(x: 120%, y: 120%)[$\|$] { 2 lt.eq k lt.eq N + 1 : delta_H\(k\)gt.eq epsilon } #scale(x: 120%, y: 120%)[$\|$] lt.eq log log R_H\(N + 1\)- log log R_H\(1\). $
Consequently the proportion of such indices tends to zero as
$N arrow.r oo$.]

] <thm:density>
#block[
#strong[Theorem 2] (One feedback vertex). #emph[Let $H$ be finite,
nonbipartite and matching-immune. Suppose that for some $a in V\(H\)$
the graph $H - a$ is a forest on $m gt.eq 2$ vertices. For every
$k gt.eq 2$,
$ 0 lt.eq delta_H\(k\)lt.eq frac(log 2 + log\(m - 1\)+ log\(k - 1\), \(k - 1\)log 2) . $
In particular $W_H\(k\)= R_H\(k\)^(1 + o\(1\))$ as $k arrow.r oo$.]

] <thm:apex>
Theorem 1 makes no feedback-vertex assumption but asserts a
density rather than all-index limit. Theorem 2 gives the
original all-index conclusion under its additional condition. Neither
theorem asserts the conjecture for arbitrary connected targets.

= The two-layer lower bound
<the-two-layer-lower-bound>
#block[
#strong[Lemma 3]. #emph[If $H$ is nonbipartite and matching-immune,
then, for $k gt.eq 1$,
$ 2 R_H\(k\)- 1 lt.eq W_H\(k + 1\)\,#h(2em) W_H\(k\)lt.eq R_H\(k\). $]

] <lem:double>
#block[
#emph[Proof.] The second inequality follows because any monochromatic
copy in an ordinary colouring remains a permissible copy when matching
edges become wild. More precisely, extend a colouring of the nonwild
edges by assigning arbitrary ordinary colours to the wild edges; a
monochromatic copy in the extension uses only allowed edges.

Let $b = R_H\(k\)- 1$. Choose a $k$-colouring of $K_b$ with no
monochromatic $H$. Form two copies of its vertex set. Within each layer
use the original colouring; colour every edge between layers in a new
colour except the $b$ edges joining corresponding vertices, which form a
maximum wild matching. A copy using only the new colour and wild edges
would be bipartite, impossible. A copy in an old colour and wild edges,
wholly contained in one layer, is also impossible. If it uses both
layers, its nonempty partition into the two preimages has crossing edges
belonging to the wild matching. Injectivity makes their preimages a
matching in $H$, contradicting matching immunity.

To establish a least-number lower bound without assuming monotonicity of
wild thresholds, order the two layers in alternating order, each
corresponding pair consecutive. The first $q lt.eq 2 b$ vertices contain
$⌊ q\/2 ⌋$ complete wild pairs, a maximum matching on that
prefix. Restrict the colouring to obtain an avoiding example at every
such order. This proves $W_H\(k + 1\)gt.eq 2 b + 1$.~◻

]
The same-layer construction with all crossing edges in a new colour and
no wild edges also gives $R_H\(k + 1\)gt.eq 2 R_H\(k\)- 1$ for every
nonbipartite $H$, without matching immunity. Since
$R_H\(1\)=\|V\(H\)\|gt.eq 3$, induction in particular gives
$ log R_H\(k\)gt.eq k log 2 #h(2em)\(k gt.eq 1\). $ The weaker bound
with $k - 1$ in place of $k$ is sufficient below.

= Proof of the density-one statement
<proof-of-the-density-one-statement>
Write $L_k = log R_H\(k\)> 0$. Lemma 3 gives
$L_(k - 1) lt.eq log W_H\(k\)lt.eq L_k$ for every $k gt.eq 2$. Thus
$ 0 lt.eq delta_H\(k\)lt.eq 1 - L_(k - 1) / L_k lt.eq log L_k - log L_(k - 1) . $
The last inequality follows from $log x lt.eq x - 1$ for $x > 0$,
applied to $x = L_(k - 1)\/L_k$. Summing over $k = 2\,dots.h\,N + 1$
yields a telescoping upper bound for the sum of the nonnegative defects;
restricting the sum to defects at least $epsilon$ proves the finite
inequality in Theorem 1.

For completeness, if $s =\|V\(H\)\|$, the usual greedy complete-graph
Ramsey argument gives $R_H\(k\)lt.eq\(k + 1\)^(k s)$. To see this, start
with that many vertices and repeatedly select a vertex together with a
largest single-colour class of edges from it to the remaining vertices,
keeping just that class as the next set. The size at each stage suffices
to make $k s$ choices, where a selected vertex has a fixed colour on all
its edges to vertices chosen later. At least $s$ selected vertices have
the same such colour, giving a monochromatic $K_s$, hence $H$. It
follows that $L_k lt.eq s k log\(k + 1\)$, so
$log L_(N + 1) = O_H\(log\(N + 1\)\)$. The fraction of exceptional
indices is at most $O_H\(log\(N + 1\)\/\(epsilon N\)\)$, tending to
zero.

= The forest-neighbourhood recurrence
<the-forest-neighbourhood-recurrence>
#block[
#strong[Lemma 4] (Classical forest embedding). #emph[Let $F$ be a
nonempty forest on $m gt.eq 2$ vertices. If a finite graph $J$ does not
contain a copy of $F$, then it has an independent set of size at least
$\|V\(J\)\|\/\(m - 1\)$.]

] <lem:forest>
#block[
#emph[Proof.] An induced subgraph of minimum degree at least $m - 1$
contains $F$. To embed it, order each tree component from a root so that
each nonroot has one earlier neighbour, and place components
successively. A new root can be placed at an unused vertex, since the
minimum degree ensures at least $m$ vertices. When placing a nonroot,
its required neighbour already has at least $m - 1$ neighbours, at most
$m - 2$ of which have previously been used other than itself, so an
unused neighbour exists. Additional edges are immaterial to a
non-induced copy. Thus every nonempty induced subgraph of $J$ has a
vertex of degree at most $m - 2$. Delete these vertices one at a time
and colour in reverse deletion order with $m - 1$ vertex colours. A
largest colour class is independent and has the required size.~◻

]
This standard argument is the forest-versus-clique Ramsey bound of
Chvátal #cite(<chvatal>) (for trees) and Stahl #cite(<stahl>) (for forests). We use only
the stated simple bound. The new application is to the ordinary
one-colour neighbourhood of a target with one feedback vertex.

#block[
#strong[Proposition 5]. #emph[For any finite simple graph $H$ such that
$H - a$ is a forest on $m gt.eq 2$ vertices, the ordinary Ramsey
thresholds satisfy
$ R_H\(k\)lt.eq k\(m - 1\)\(R_H\(k - 1\)- 1\)+ 2\,#h(2em) k gt.eq 2 . $]

] <prop:rec>
#block[
#emph[Proof.] Put $r = R_H\(k - 1\)$ and consider a $k$-edge-colouring
of the complete graph on the right-hand side of the inequality, with no
monochromatic $H$. Fix a vertex $v$. Some colour-$i$ neighbourhood of
$v$ has more than $\(m - 1\)\(r - 1\)$ vertices. The colour-$i$ graph on
that neighbourhood cannot contain $H - a$, because its copy together
with $v$ would contain $H$ in colour $i$. This reasoning needs no
condition that $a$ be adjacent to every other vertex in $H$: all
required edges incident to $a$ are available, and any surplus edges can
be ignored. By Lemma 4, that neighbourhood contains a
colour-$i$ independent set of at least $r$ vertices. Its edges use only
the remaining $k - 1$ colours, so by definition of $r$ it contains a
monochromatic $H$, a contradiction.~◻

]
Combining Proposition 5 and Lemma 3, and putting
$d = m - 1 gt.eq 1$, gives
$ frac(R_H\(k\), W_H\(k\)) lt.eq frac(k d\(R_H\(k - 1\)- 1\)+ 2, 2 R_H\(k - 1\)- 1) lt.eq k d lt.eq 2 d\(k - 1\)\,#h(2em) k gt.eq 2 . $
For the middle inequality, put $b = R_H\(k - 1\)- 1 gt.eq 1$ and note
$k d b + 2 lt.eq k d\(2 b + 1\)$. Taking logarithms and using
$log R_H\(k\)gt.eq\(k - 1\)log 2$ gives Theorem 2.

= A nonuniversal feedback vertex example
<a-nonuniversal-feedback-vertex-example>
Let $H$ have vertices $0\,1\,2\,3\,4\,5$ and edges
$ 12\,med 13\,med 14\,med 25\,med 02\,med 03\,med 04\,med 05 $ where
$i j$ denotes an unordered edge. Deletion of vertex $0$ leaves the tree
with edges $12\,13\,14\,25$. The triangle $0\,2\,5$ makes $H$
nonbipartite, and no vertex is universal.

To verify matching immunity, consider any two-colouring of its vertices
whose crossing edges form a matching. The triangle forces vertices
$0\,2\,5$ into one class, since a nonconstant Boolean colouring of a
triangle has two crossing edges sharing a vertex. If vertex $1$ were in
the other class, edge $12$ would cross and force both vertices $3\,4$ to
be in the class of $1$. Then $03$ and $04$ would cross, a contradiction.
Thus $1$ is in the class of $0$. Each of $3\,4$ is joined to both $0$
and $1$, so it too must be in that class. Every vertex is in the same
class, proving absence of a matching cut. Theorem 2 applies with
$m = 5$.

= A separate same-colour finite transfer
<a-separate-same-colour-finite-transfer>
For $t gt.eq 1$, call a nonempty target $H$ ordered of width $t$ if it
admits a construction starting at one vertex and repeatedly attaching a
nonempty set of at most $t$ fresh vertices, with all edges between the
old and new sets incident to one old attachment vertex. Edges within the
new set and edges from its attachment vertex may be missing. This
definition specifies the class used by the following theorem; it does
not require every attached block to be a clique.

#block[
#strong[Theorem 6]. #emph[Let $H$ be ordered of width $t$,
$s =\|V\(H\)\|$, $k gt.eq 1$, and suppose every $k$-edge-colouring of
$K_r$ contains a monochromatic $K_(t + 1)$, for $r gt.eq 1$. Then
$ R_H\(k\)lt.eq\[2 k\(s - 1\)t + 1\]\(r - 1\)+ 1 . $ The number of
colours remains $k$.]

] <thm:same>
#block[
#emph[Proof.] We first describe an edge-deletion lemma. A vertex of a
graph is supported if it lies in a clique of order $t + 1$. A supported
vertex is rich if its neighbourhood contains $s$ pairwise disjoint
cliques of size $t$. Suppose $F$ does not contain $H$. As long as a
supported vertex $v$ is not rich, choose a maximal collection of
disjoint $t$-cliques in its current neighbourhood. Its union has at most
$\(s - 1\)t$ vertices, and hits every $t$-clique in that neighbourhood.
Delete the edges joining $v$ to this union. The vertex $v$ is no longer
supported, and deletions can never make it supported again. Charge each
deleted edge to its chosen vertex. The finite procedure therefore
terminates with each vertex charged at most $\(s - 1\)t$ edges.

If a $\(t + 1\)$-clique survived, start embedding $H$ at one of its
vertices. Every supported vertex of the residual graph is now rich. For
the next attachment, choose a disjoint $t$-clique in the neighbourhood
of the already embedded attachment vertex avoiding all other used
vertices. This is possible because fewer than $s$ previously used
vertices can meet at most that many of the disjoint cliques. Place the
new vertices in that clique. The required edges are present (extra edges
cause no difficulty), and all new vertices are themselves supported by
the clique with its attachment vertex. Iterating would embed $H$, a
contradiction. Hence the residual graph is $K_(t + 1)$-free.

Now consider a $k$-edge-colouring avoiding monochromatic $H$. Apply the
lemma to each colour graph. The union of all deleted edges can be
oriented from the charged vertices, with outdegree at most
$k\(s - 1\)t$. Therefore every induced subgraph has average degree at
most $2 k\(s - 1\)t$ and admits a vertex of degree at most that number.
Greedy vertex colouring gives an independent set of size at least
$ frac(\[2 k\(s - 1\)t + 1\]\(r - 1\)+ 1, 2 k\(s - 1\)t + 1) > r - 1 . $
Within this set no deleted edge occurs, so its original $k$ colours
avoid monochromatic $K_(t + 1)$. This contradicts the defining property
of $r$.~◻

]
For example, the graph consisting of two triangles sharing one vertex is
ordered of width two and has five vertices. Theorem 6 gives the
same-colour upper bound $\(16 k + 1\)\(R_(K_3)\(k\)- 1\)+ 1$ for it. The
local packing and colouring technique is related to Bollobás and West
#cite(<bollobaswest>) and to Santra's work #cite(<santra>) on induced exclusions in
square- and diamond-free graphs. Theorem 6 uses non-induced
copies in arbitrary hosts and is an explicit same-palette comparison. No
general equivalence with all block-cut tree classes or converse deletion
classification is needed in its statement.

= Tree attachments to a stable seed
<tree-attachments-to-a-stable-seed>
The matching-immunity hypothesis can be imposed on a smaller seed
instead of the entire target. Let $G$ have $s gt.eq 2$ vertices and let
$H = G\[C\]$ be a nonempty induced subgraph without isolated vertices.
Say that $G$ is a leaf extension of $H$ if the remaining vertices can be
ordered so that each has at most one neighbour among $C$ and its
predecessors. This allows zero neighbours, hence separate forest
components, as well as ordinary rooted tree attachments. The seed itself
is also an allowed extension.

#block[
#strong[Theorem 7] (Leaf extension). #emph[For a leaf extension as above
and every $k gt.eq 1$,
$ R_H\(k\)lt.eq R_G\(k\)lt.eq #scale(x: 120%, y: 120%)[$\($] 2 k\(s - 2\)+ 1 #scale(x: 120%, y: 120%)[$\)$]\(R_H\(k\)- 1\)+ 1\,#h(2em) W_H\(k\)lt.eq W_G\(k\). $
Suppose in addition that $R_H\(k\)gt.eq 2^(k - 1) + 1$ for every
$k gt.eq 1$. Suppose also that $log W_H\(k\)\/log R_H\(k\)arrow.r 1$.
Then $ frac(log W_G\(k\), log R_G\(k\)) arrow.r 1 . $ In particular this
applies when $H$ is nonbipartite, matching-immune, and contains a vertex
whose deletion leaves a forest on at least two vertices. The full graph
$G$ need not be matching-immune.]

] <thm:leaf>
#block[
#emph[Proof.] Let $F$ be a $G$-free finite graph. Repeatedly remove any
vertex of degree at most $s - 2$ in the current induced graph, recording
the edges from it to its still-present neighbours as outgoing deletions.
In the final graph on the original vertex set retain all edges not
recorded, so the removed vertices are isolated. The remaining vertex set
$T$, if nonempty, induces a graph of minimum degree at least $s - 1$ in
$F$. Any copy of $H$ in the survivor lies entirely in $T$, because $H$
has no isolated vertices. Extend this copy greedily in the prescribed
leaf order: if a new vertex has an earlier neighbour, its image has at
least $s - 1$ neighbours in $T$, at most $s - 2$ of which can be used
already (the image itself is not its neighbour); if there is no earlier
neighbour then any unused vertex of $T$ suffices, since $\|T\|gt.eq s$.
This embeds $G$ in $F$, a contradiction. Thus the outgoing deletion
budget $s - 2$ at each vertex makes $F$ free of $H$.

Use this deletion separately in every colour of an assumed $G$-avoiding
colouring of the complete graph on
$ N = #scale(x: 120%, y: 120%)[$\($] 2 k\(s - 2\)+ 1 #scale(x: 120%, y: 120%)[$\)$]\(R_H\(k\)- 1\)+ 1 $
vertices. The union of all deleted edges has at most $k\(s - 2\)\|S\|$
edges in every induced subset $S$, by charging each deleted edge to one
endpoint in $S$. It is therefore $2 k\(s - 2\)$-degenerate. An
independent set of size at least $R_H\(k\)$ follows by proper colouring
of this union. All original pairwise colour assignments on this
independent set survive in their respective colours, and the definition
of $R_H\(k\)$ yields a monochromatic $H$, a contradiction. The two lower
bounds are immediate from the uncoloured subgraph inclusion
$H subset.eq G$ applied to the respective finite forcing predicates; in
particular the wild lower bound compares their actual least thresholds
with the same maximum-matching convention.

For the limit let $L_H = log R_H\(k\)$ and $L_G = log R_G\(k\)$. Both
are positive since $H$ has an edge. Put $D_k = log\(2 k\(s - 2\)+ 1\)$\;
the bounds give $0 lt.eq L_G - L_H lt.eq D_k$. Since
$W_H\(k\)lt.eq W_G\(k\)lt.eq R_G\(k\)$ and $W_H\(k\)lt.eq R_H\(k\)$, for
$k gt.eq 2$ we obtain
$ 0 lt.eq 1 - frac(log W_G\(k\), L_G) lt.eq (1 - frac(log W_H\(k\), L_H)) + frac(D_k, \(k - 1\)log 2) . $
The last summand tends to zero. This proves the asserted limit. For the
final statement use Theorem~2 and the exponential seed bound
already proved above.~◻

]
The paw graph, a triangle with one pendant edge, illustrates the
distinction. The triangle seed has all the required properties, while
removal of the pendant edge is a matching deletion disconnecting the
paw. Thus the paw is not matching-immune but satisfies the original
logarithmic stability conclusion. The formal control adding a second
seed neighbour to the pendant vertex fails the one-step leaf condition;
the result does not assert unrestricted adding of edges or cycles. The
role of the no-isolates condition is explicit in the edge-deletion
argument: without it, vertices of a seed copy in the survivor need not
all belong to the degree core.

The native proof implements the inductive order as `LeafTail`, peels an
actual finite graph while preserving a bounded outgoing deletion budget,
and extends an injective partial embedding within the degree core. The
principal original-threshold declarations are
`WildRamseyLeafTransfer.``leaf_R_bound`,
`WildRamseyLeafLimit.``pointwise_of_same_colour`, and
`apex_leaf_pointwise`. The independent example `WildRamseyLeafAudit.` \
`paw_pointwise_original` and `paw_not_immune` uses the same actual least
Ramsey predicates. Four added native modules and 18 fresh-import
standard-axiom reports verify these results, including reverse embedding
for the zero-attachment case and the two-neighbour negative control.

= Amalgamations at universal roles
<amalgamations-at-universal-roles>
The preceding comparison has a second extension that permits new cycles.
Let $H$ have $h gt.eq 2$ vertices and a universal vertex, meaning a
vertex adjacent to every other vertex. Construct a target $G$ starting
from an induced copy of $H$. Keep track of every vertex that has
appeared as a universal vertex of one of the copies. At each subsequent
step attach another induced copy of $H$, identifying one of its
universal vertices with a single previously recorded vertex. All other
vertices of the new copy are fresh, and no edge from such a fresh vertex
to a previously present vertex is allowed except at the shared root.
Record the images of the universal vertices of the new copy as well.
Call this a universal-role amalgamation. This condition is on the
target; the host copies used in Ramsey embeddings are still non-induced.

#block[
#strong[Theorem 8] (Universal-role amalgamation). #emph[Let $G$ be a
universal-role amalgamation of $H$, of order $g$. Put
$c =\(g - h\)\(h - 1\)$. Then for every $k gt.eq 1$,
$ R_H\(k\)lt.eq R_G\(k\)lt.eq\(2 k c + 1\)\(R_H\(k\)- 1\)+ 1 . $ Also
$W_H\(k\)lt.eq W_G\(k\)$. If $R_H\(k\)gt.eq 2^(k - 1) + 1$ and
$log W_H\(k\)\/log R_H\(k\)arrow.r 1$, the same logarithmic ratio tends
to one for $G$. In particular any such amalgamation of a nonbipartite
matching-immune seed with a one-vertex deletion leaving a forest of
order at least two satisfies the original all-index stability
conclusion.]

] <thm:amalgam>
#block[
#emph[Proof.] We use a bounded outgoing edge-deletion procedure, but the
supported vertices now refer to the roles of a fixed graph $H$ rather
than cliques. Call a host vertex supported if it is the universal-role
image of some copy of $H$. Put $q = g - h + 1$. A supported vertex $v$
is rich if it admits $q$ copies of $H$ rooted at $v$ in a universal
role, with pairwise disjoint sets of their other $h - 1$ vertices.

Let $F$ be a $G$-free graph. If $v$ is supported but not rich, take a
maximal disjoint collection of the nonroot image sets of rooted copies.
There are at most $q - 1$ such sets, each with $h - 1$ vertices. Every
rooted copy meets their union away from $v$. As its root is universal in
$H$, deletion of the edges from $v$ to this union destroys every rooted
copy at $v$. Charge these at most $\(q - 1\)\(h - 1\)= c$ edges to $v$.
Repeat this operation until every supported vertex is rich. Deletions
never create new support, so a treated vertex cannot be treated again,
and this terminates with the stated budget per vertex.

If a copy of $H$ survives, start the embedding of $G$ in that copy.
Every image of a recorded universal role is now supported. At the next
attachment, the shared root has such an image; choose a family of $q$
disjoint nonroot sets at that vertex. Before adding $h - 1$ new vertices
there are at most $g -\(h - 1\)$ vertices of $G$ embedded, and hence at
most $g - h = q - 1$ used images other than the shared root. Some
nonroot set in the family avoids them all. Any universal vertices of $H$
may be exchanged by a graph automorphism, since both are adjacent to all
other vertices. Thus the fresh rooted copy has the required universal
role (irrespective of which universal role its original parametrization
supplied). Extend the embedding, preserving all the previously recorded
supported images, and recording the new universal images. Because there
are no other old-new edges in the target and host embeddings need not be
induced, this gives an embedding of the next target stage. Continuing
through all attachments embeds $G$ in $F$, a contradiction. The residue
is therefore $H$-free.

Use the same-colour independent-set argument of Theorem~7 with
outgoing budget $c$ for each colour graph. This gives the stated upper
bound. The lower bounds are copy monotonicity of the actual least
numbers, as $G$ contains $H$. The logarithmic limit follows from the
same analytic inequality, replacing $s - 2$ by $c$ in $D_k$. The last
assertion then follows from Theorem~2 and its exponential seed
bound.~◻

]
For a concrete example take the diamond $H = K_4 - e$, labelled so that
$0\,1$ are the two universal vertices and $2\,3$ are the nonadjacent
vertices. It is nonbipartite and matching-immune: the two triangles
share their universal edge, and any cut separating a triangle has two
crossing edges incident to a common vertex. Removal of a universal
vertex leaves a tree on three vertices. Attach three diamonds in a chain
on the respective vertex sets
$ { 0\,1\,2\,3 }\,#h(2em) { 1\,4\,5\,6 }\,#h(2em) { 4\,7\,8\,9 }\, $
with the universal-role pairs ${ 0\,1 }$, ${ 1\,4 }$ and ${ 4\,7 }$, and
no other edges. The first and third blocks contain vertex-disjoint
triangles, so deleting any one vertex leaves at least one triangle. This
ten-vertex graph has no one-vertex deletion making it acyclic, yet
Theorem~8 applies. Its same-colour comparison has
$c =\(10 - 4\)\(4 - 1\)= 18$. The exact native graph and both the
nonexistence of a feedback vertex and the pointwise conclusion have been
checked independently.

Finally the exponential lower bound is inherited by every amalgamation
via copy monotonicity. Hence Theorem~7 can then be applied to a
leaf extension of that amalgamation, without needing matching immunity
of the intermediate target. This is a consequence of the verified
transfer theorems, not a classification of every graph with a block-cut
tree. In particular amalgamation at an arbitrary nonuniversal vertex is
outside the construction.

The native five-module increment defines `Amalgam` on the actual current
vertex set and recorded universal-role set. The partial embedding
preserves support for each recorded vertex, uses a fresh copy after
avoiding at most $q - 1$ used nonroot images, and verifies the
automorphism exchanging universal vertices. The main declarations are
`WildRamseyUniversalLimit.``amalgam_R_bound`, `amalgam_pointwise`, and
`apex_amalgam_pointwise`. The independent ten-vertex example is
`WildRamseyUniversalAudit.` \ `chain_pointwise_original`, with
`chain_no_apex` \ and the `nonuniversal_role_excluded` control. All 17
independent axiom reports use only standard Lean axioms.

= Additive deletion budgets for successive extensions
<additive-deletion-budgets-for-successive-extensions>
The preceding two structural constructions can be composed with one
application of the same-colour transfer rather than by multiplying the
two resulting Ramsey factors.

For a graph $F$, let $F without a$ denote the survivor of outgoing
deletion sets $a\(x\)$: a real edge $x y$ survives exactly when
$y in.not a\(x\)$ and $x in.not a\(y\)$. Suppose that every $G$-free
graph admits such deletions of budget $c$ per vertex making it $J$-free,
and every $J$-free graph admits deletions of budget $d$ making it
$H$-free. Apply the second procedure to the first survivor. Since
$ \(F without a\)without b = F without\(a union b\),#h(2em)\|a\(x\)union b\(x\)\|lt.eq c + d, $
we obtain the $H$-free survivor with the single outgoing budget $c + d$.
This does not require that the two procedures commute or that their
individual choices are independent.

#block[
#strong[Theorem 9] (Additive composition). Let $H$ be a seed on $h gt.eq 2$ vertices with a
universal vertex. Suppose the target $G$, of order $g$, is a leaf
extension of an induced core $J = G\[C\]$ on $j$ vertices, where $J$ is
a universal-role amalgamation of $H$. Put
$ b =\(g - 2\)+\(j - h\)\(h - 1\). $ Then, for every number of colours
$k gt.eq 1$,
$ R_H\(k\)lt.eq R_G\(k\)lt.eq\(2 k b + 1\)\(R_H\(k\)- 1\)+ 1 . $ The
exponential ordinary lower bound and pointwise logarithmic stability
transfer from $H$ to $G$ as in the preceding theorems. In particular
they hold for such a construction starting from a nonbipartite
matching-immune one-feedback-vertex seed.

]
#block[
#emph[Proof.] The seed is nonempty and has no isolates, since it has a
universal vertex and at least two vertices. Each attachment connected to
a universal role preserves the absence of isolates in the core. The core
therefore meets the hypotheses of the deletion procedure for leaf
extensions, which takes a $G$-free host to a $J$-free survivor with
budget $g - 2$. The universal-role stripping procedure then takes this
survivor to an $H$-free graph with budget $\(j - h\)\(h - 1\)$. Compose
these two actual deletions as above. The same-colour independent-set
argument now gives the upper bound using budget $b$. The lower bound and
the exponential bound are inherited by the genuine copy of $H$ in $G$.
The previous logarithmic transfer argument applies to this linear-in-$k$
same-colour factor; neither $J$ nor $G$ is required to be
matching-immune.~◻

]
For positive $k,c,d$ the arithmetic inequality
$ 2 k\(c + d\)+ 1 <\(2 k c + 1\)\(2 k d + 1\) $ is strict, the
difference being $4 k^2 c d$. Thus the additive proof gives a strictly
smaller comparison factor than the two successive transfer factors when
both budgets are positive. This is an improvement of the demonstrated
bound, not an optimality assertion for the Ramsey numbers.

For the preceding ten-vertex chain of diamonds, attach one additional
leaf to obtain an eleven-vertex target. Its two budgets are $9$ and
$18$, so the combined comparison factor is $54 k + 1$ rather than
$\(18 k + 1\)\(36 k + 1\)$. The exact graph, core and leaf embeddings
are checked natively. The negative controls exclude a two-neighbour new
vertex from this leaf construction, and show that strict arithmetic
improvement need not hold when one of the budgets is zero. The
declarations `compose_deletions`, `amalgam_leaf_R_bound_native` and
`apex_amalgam_leaf_pointwise` implement the proof on native finite
graphs and their actual least Ramsey thresholds.

= Stability between two graph copies
<stability-between-two-graph-copies>
The extension of a stable seed need not itself have an attachment
description. We can instead compare it with a larger target for which an
adequate ordinary Ramsey bound has been proved.

#block[
#strong[Theorem 10] (Graph-copy sandwich). Let finite graphs $H,G,F$ admit graph-copy maps
$H arrow.r.hook G arrow.r.hook F$, not necessarily induced, and suppose
$H$ has an edge. If
$ frac(log W_H\(k\), log R_H\(k\)) arrow.r 1,#h(2em) frac(log R_H\(k\), log R_F\(k\)) arrow.r 1, $
then $log W_G\(k\)\/log R_G\(k\)arrow.r 1$. A sufficient condition for
the second limit is that, for fixed integers $c > 0,d gt.eq 0$,
$ R_F\(k\)lt.eq c k^d R_H\(k\),#h(2em) R_H\(k\)gt.eq 2^(k - 1) + 1 quad\(k gt.eq 1\). $

]
#block[
#emph[Proof.] Copy monotonicity compares the actual least forcing
thresholds: $W_H\(k\)lt.eq W_G\(k\)lt.eq R_G\(k\)lt.eq R_F\(k\)$. All
ordinary logarithms are positive, since the seed has an edge.
Consequently
$ frac(log W_H\(k\), log R_H\(k\)) frac(log R_H\(k\), log R_F\(k\)) med lt.eq med frac(log W_G\(k\), log R_G\(k\)) med lt.eq med 1 . $
The first assertion follows by squeezing. For the polynomial condition,
monotonicity gives $R_H\(k\)lt.eq R_F\(k\)$, and
$ 0 lt.eq 1 - frac(log R_H\(k\), log R_F\(k\)) lt.eq frac(log c + d log k, \(k - 1\)log 2) #h(2em)\(k gt.eq 2\). $
The upper bound tends to zero. This proves the second assertion.~◻

]
In particular, such comparisons can be composed along any fixed finite
chain: if $R_J\(k\)lt.eq c k^d R_H\(k\)$ and
$R_F\(k\)lt.eq e k^f R_J\(k\)$, then
$R_F\(k\)lt.eq c e k^(d + f) R_H\(k\)$, multiplying constants and adding
exponents. A linear same-palette bound from either extension theorem or
their additive composition therefore supplies a polynomial comparison to
verify the sandwich hypothesis. There is no structural assumption on the
intermediate target $G$, but the upper ordinary comparison is essential.

For an explicit new intermediate graph, delete vertex $6$ from the
ten-vertex chain of diamonds specified above. The remaining nine
vertices consist of the first and third diamonds and the middle triangle
${ 1,4,5 }$, connected as before. The graph contains a diamond and is
contained in the ten-vertex chain. Hence the sandwich theorem and the
chain's ordinary comparison prove pointwise stability for this
nine-vertex target. It has no one-feedback-vertex forest deletion,
because the triangles on ${ 0,1,2 }$ and ${ 4,7,8 }$ are disjoint.
It is not a full universal-role amalgamation of the diamond: such a
graph starts with four vertices and adds three vertices at every
attachment, and nine is not of the form $4 + 3 q$. These are actual
native negative controls, not a characterization of all possible
eligible seeds or construction types.

The nine-vertex graph also embeds into the eleven-vertex chain-plus-leaf
target in the preceding section. The native theorem
`amalgam_leaf_subgraph_pointwise` applies the additive comparison
directly to any intermediate copy, and its independent example
`mixed_through_additive_supergraph` checks the explicit embeddings for
this second proof of the same limit. The abstract and fixed-degree
native declarations are `sandwich_of_log_equivalence`,
`poly_log_equivalence` and `sandwich_poly_pointwise`  the direct
nine-vertex example is `mixed_pointwise_original`. The additive and
sandwich increments comprise three and four modules, respectively, with
22 and 23 standard-axiom reports, including ten independent checks in
each increment. All limits refer to the actual ordinary and
wild-matching Ramsey thresholds of the original problem.

= Independent feedback sets
<independent-feedback-sets>
The contribution of this edition is an ordinary Ramsey recurrence for an
arbitrary nonempty independent feedback set, and its application to the
actual wild-matching threshold. The recurrence replaces the single
neighbourhood used for Theorem 2 by a large common
neighbourhood. It therefore treats targets whose induced complement of a
single vertex is never a forest.

#block[
​<lem:common> Let $q gt.eq 2$, $s gt.eq 1$ and $N gt.eq 4 s q + 2$. Every
$q$-colouring of $K_N$ admits a colour $i$ and a set $P$ of $s$ vertices
whose common colour-$i$ neighbourhood $U$ satisfies
$ N lt.eq\(4 q\)^s\|U\|. $

]
#block[
#emph[Proof.] One colour graph $A$ has degree sum at least
$N\(N - 1\)\/q$. Put $D = floor.l\(N - 1\)\/\(2 q\)floor.r$ and
$b = D - s + 1$. The size assumption gives $D gt.eq s$, $4 q b gt.eq N$,
and $2 q D lt.eq N - 1$. Thus $A$ has degree sum at least $2 D N$.
Repeatedly deleting a vertex of degree less than $D$ leaves a nonempty
induced subgraph $J$ of minimum degree at least $D$: otherwise the sum
of deletion degrees would be less than $D N$, contrary to the original
edge count.

Write $h =\|V\(J\)\|$. For any set $P_j$ of $j < s$ vertices of $J$, let
$U_j$ denote their common neighbourhood within $J$, with $U_0 = V\(J\)$.
Each vertex of $U_j$ has at least $D - j gt.eq b$ neighbours outside
$P_j$. Counting these incidences from $V\(J\)without P_j$ shows that
some vertex $x$ outside $P_j$ has at least $b\|U_j\|\/h$ neighbours in
$U_j$. Adding $x$ gives $h\|U_(j + 1)\|gt.eq b\|U_j\|$. Induction yields
$b^s lt.eq h^(s - 1)\|U_s\|$. Since $h lt.eq N$ and $4 q b gt.eq N$, it
follows that $N^s lt.eq\(4 q\)^s N^(s - 1)\|U_s\|$. Cancelling the
positive factor $N^(s - 1)$ proves the result for the full common
neighbourhood $U supset.eq U_s$.~◻

]
#block[
​<thm:feedback> Let $G$ be finite, nonbipartite and matching-immune.
Suppose that $S subset.eq V\(G\)$ is independent with $s =\|S\|gt.eq 1$
and that $G - S$ is a forest on $f gt.eq 2$ vertices. Set
$C = 4^s\(f - 1\)+ 4 s + 1$. For every $q gt.eq 2$,
$ R_G\(q\) & lt.eq\(4 q\)^s\(f - 1\)\(R_G\(q - 1\)- 1\)+ 4 s q + 2\,\
R_G\(q\) & lt.eq C q^s W_G\(q\)\,\
0 lt.eq delta_G\(q\) & lt.eq frac(log C + s log q, \(q - 1\)log 2) . $
Consequently $W_G\(q\)= R_G\(q\)^(1 + o\(1\))$.

]
#block[
#emph[Proof.] Put $r = R_G\(q - 1\)$ and
$N =\(4 q\)^s\(f - 1\)\(r - 1\)+ 4 s q + 2$. Suppose a $q$-colouring of
$K_N$ avoids a monochromatic $G$. Lemma 11 provides $P$ and $U$
with $\|P\|= s$ and $\|U\|>\(f - 1\)\(r - 1\)$. The sets $P$ and $U$ are
disjoint since the colour graph has no loops. If the colour-$i$ graph on
$U$ contained $G - S$, any bijection from $S$ onto $P$ would extend the
copy to a colour-$i$ copy of $G$. All required cross edges exist and $S$
has no internal edges. Thus the colour-$i$ graph on $U$ avoids the
forest $G - S$. Lemma 4, the classical forest-versus-clique
bound @chvatal @stahl, supplies an independent set of at least $r$
vertices in this graph. Its edges use $q - 1$ colours, which forces a
monochromatic $G$ by the definition of $r$. This contradiction proves
the recurrence; that finite argument does not need matching immunity.

For $q gt.eq 2$, $s gt.eq 1$ and $r gt.eq 2$, the recurrence right-hand
side is at most $C q^s r$. By Lemma 3,
$W_G\(q\)gt.eq 2 r - 1 gt.eq r$ and $W_G\(q\)lt.eq R_G\(q\)$. Taking
logarithms and using $log R_G\(q\)gt.eq\(q - 1\)log 2$ gives the
displayed defect bound. Its right-hand side tends to zero, proving the
claimed pointwise limit of the original Ramsey numbers.~◻

]
#block[
​<prop:tripartite> For every integer $s gt.eq 2$, the complete tripartite
graph $G = K_(s\,2\,1)$ satisfies Theorem 12, but deleting
any one vertex of $G$ leaves a graph containing a cycle.

]
#block[
#emph[Proof.] The part of size $s$ is independent and its complement is
the three-vertex path, while choosing one vertex from each part gives a
triangle. Let $u$ be the vertex in the singleton part. It is universal,
and every other vertex has a neighbour other than $u$. After deleting
any matching, all vertices except possibly one remain joined directly to
$u$. If the edge from $u$ to $x$ is deleted, another neighbour $y$ of
$x$ remains joined both to $x$ and to $u$, since the deleted edges form
a matching. Hence $G$ is matching-immune.

Deleting $u$ leaves $K_(s\,2)$ containing a four-cycle. Deleting a
vertex from either nonsingleton part leaves all three parts nonempty,
and therefore leaves a triangle.~◻

]
This establishes a uniform infinite family outside the apex-forest
condition, not a classification of all graphs covered by the earlier
transfer theorems. The complete graph $K_4$ is outside the new
condition: an independent set has size at most one, and removing at most
one vertex leaves a triangle. The unrestricted Conjecture 2.2 of
Crawford et al. @crawford remains open.

= Formalization
<formalization>
The formalization works with finite native Mathlib `SimpleGraph`s.
Ordinary edge colourings are symmetric maps on the complete vertex set;
their diagonal entries are ignored. Wild edges are a maximum matching
subgraph of the complete graph, and the verified cardinality bridge
gives twice its edge count equal to the number of matched vertices. A
maximum matching exists, and the canonical prefix matching has the
necessary maximum size. The matching-immune premise quantifies over
every native matching deleted from the target. Nonbipartiteness excludes
any proper Boolean vertex colouring. The ordinary and wild numbers are
actual least thresholds, not abstract sequences supplied by a user.

The principal declarations are

- `WildRamseyOriginalDensity.``doubled_original`, `original_bad_count`,
  `original_density`\;

- `WildRamseyApexForest.` \ `apex_ordinary_recurrence`, \
  `apex_forest_defect_bound`, \ `apex_forest_pointwise`\;

- `WildRamseySameColour.same_colour_transfer`\;

- `WildRamseyApexAudit.six_pointwise` \ and
  `WildRamseyBlockAudit.bowtie_same_colour`.

The internal index $n$ of the least numbers `R H n` and `W H n` denotes
$n + 1$ colours, so their appearance at $n + 1$ in the ratio denotes
$k = n + 2$. The density theorem uses precisely the successive positive
colour counts starting at two. The defect bound in Theorem 2
uses the same translation. The proof of the forest-free independent-set
lemma extracts a native leaf order from acyclicity; it does not assume a
supplied ordering.

A fresh import independently checked the theorem signatures, including
the six-vertex nonuniversal example and native matching-cut equivalence,
and checked the density theorem on an actual triangle. The controls
reject a cyclic forest, an invalid matching or a forbidden
block-crossing attachment. Axiom reports use only the standard Lean
axioms of propositional extensionality, choice and quotient soundness.
The combined 37 native source modules include the four leaf, five universal-amalgam, three additive-composition and four polynomial-sandwich modules. Versioned source, exact dependency pins,
build order, immutable source hashes and verification receipts accompany
the development.

The independent-feedback increment has eight new mathematical modules and sixteen necessary historical source snapshots for the Lean 4.38 ABI. The 76 declarations (47 theorems and 29 definitions) use only standard axioms or subsets; 17 direct bindings check the locked propositions. Principal terminals are `ordinary_recurrence`, `polynomial_comparison`, `polynomial_defect`, `original_pointwise`, `tripartite_pointwise`, and `tripartite_no_apex`. The false singleton assertion was rejected in native Lean. The public replay compiled 24 modules with no old-ABI objects reused and passed kernel export and 76 axiom checks; the old 4.35 owner was not selected. See #link("https://github.com/zycxfyh/math-public/tree/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438")[public source and evidence] and #link("https://github.com/zycxfyh/math-public/actions/runs/53308514331/job/165090379186")[public replay].

#strong[Contribution and AI disclosure.] Zihan Xi directed the research, selected the scope, designed the verification approach, coordinated work and made release decisions. AI assistants contributed mathematical exploration, proof construction, Lean formalization, verification and manuscript preparation. The independent-feedback recurrence extends the earlier apex result using a common-neighbourhood argument; the source problem and classical forest bound are cited above.

#bibliography(("references.bib"))
