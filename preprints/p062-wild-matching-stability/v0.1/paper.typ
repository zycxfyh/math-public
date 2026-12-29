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
  title: [Wild-matching Ramsey stability for graphs with one feedback
vertex, and a density-one result],
  date: [29 December 2026, version 0.1],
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
vertex, without increasing the number of colours. These results are
formally verified in Lean.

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
Versioned source, exact dependency pins, build order, immutable source
hashes and verification receipts accompany the development.

#bibliography(("references.bib"))
