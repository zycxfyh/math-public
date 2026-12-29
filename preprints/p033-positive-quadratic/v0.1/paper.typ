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
  title: [A sharp degree bound and a graph criterion for nonnegative
quadratic plenary maps],
  date: [29 December 2026, version 0.1],
  abstract-title: [Abstract],
  abstract: [For a quadratic polynomial map in $n gt.eq 1$ rational
variables, with no constant terms, nonzero coordinates and nonnegative
coefficients, we give an exact criterion for bounded degrees of its
iterates. Boundedness is equivalent to the absence of a quadratic
dependency edge internal to a strongly connected component. If bounded,
every iterate has degree at most $2^(n - 1)$, and this bound is
attained. For weight-one squaring maps of baric algebras the criterion
is equivalent to the plenary train property. The extremal family has
both dimension and principal train rank $n + 1$, attaining
$2^("rank" - 2)$. The statements, including the original train identity
and exact rank of the example, are formalized in Lean.

],
  pagenumbering: "1",
  cols: 1,
  doc,
)


= The problem and the nonnegative class
<the-problem-and-the-nonnegative-class>
For a commutative, not necessarily associative baric algebra over
$bb(Q)$, let $omega : A arrow.r bb(Q)$ be a nonzero multiplicative
linear weight, $N = ker omega$, and let $e$ be an idempotent of weight
one. Every weight-one element has the form $x = e + u$ with $u in N$.
Its squaring is $e + Phi\(u\)$, where $ Phi\(u\)= 2 e u + u^2 . $ Write
$x^(\[1\]) = x$ and $x^(\[k + 1\]) =\(x^(\[k\])\)^2$. Then
$x^(\[k + 1\]) = e + Phi^k\(u\)$, with $Phi^0$ the identity map. A
plenary train relation is a nonzero linear relation between these
normalized powers, with coefficients independent of $x$. Piontkovski and
Zitan #cite(<pz>, supplement: [Proposition 3.5]) show that the plenary condition is equivalent
to local finiteness of $Phi$ and to bounded degrees of its iterates.
Related results on locally finite polynomial endomorphisms are due to
Furter and Maubach #cite(<fm>), as recalled there. Their Question 9.3 asks for
an upper bound on the maximum iterate degree in terms of the dimension
and train rank. This note gives a sharp bound and a combinatorial
criterion for a nonnegative quadratic subclass.

Fix a basis of $N$ of size $n gt.eq 1$. We consider the maps
$ F_i\(x\)= sum_(j in L_i) a_(i j) x_j + sum_(\(j comma l\)in Q_i) b_(i j l) x_j x_l comma #h(2em) 0 lt.eq i < n comma  #h(1em) "(1)" $
where all listed coefficients are positive rationals and at least one
term is listed for each output. The sets $L_i comma Q_i$ may be empty
separately, but not both. An ordered pair may repeat its index, so a
square is allowed. Unlisted terms are zero. The nonnegative coefficient
condition is in this fixed basis, not an invariant claim under arbitrary
changes of coordinates.

Form a directed dependency graph on the $n$ coordinates. For a linear
term in output $i$ insert $i arrow.r j$. For a quadratic term $\(j comma l\)$
in output $i$ insert $i arrow.r j$ and $i arrow.r l$, marking both as
quadratic edges (if an edge also occurs linearly, keep its quadratic
mark). A self-loop is an internal edge of its one-vertex strongly
connected component.

#block[
#strong[Theorem 1]. #emph[For (1), the following
are equivalent:]

+ #emph[The degrees of all iterates $F^k$, $k gt.eq 0$, are bounded.]

+ #emph[There are positive integer weights $w_i$ such that
  $ w_j lt.eq w_i #h(1em) \(j in L_i\) comma #h(2em) w_j + w_l lt.eq w_i #h(1em) \(\(j comma l\)in Q_i\). $]

+ #emph[No quadratic dependency edge is internal to a strongly connected
  component.]

#emph[Whenever these conditions hold,
$ deg\(F^k\)lt.eq 2^(n - 1) #h(2em)\(k gt.eq 0\). $ The bound is sharp
for every $n gt.eq 1$.]

] <thm:main>
Linear cycles are permitted; even one internal quadratic edge is not.
Thus the statement requires neither absence of all cycles nor a
triangular coordinate map as a hypothesis.

= Proof of the graph criterion
<proof-of-the-graph-criterion>
Set $d_i\(k\)= deg\(F_i^k\)$, where $F_i^k$ is the $i$th coordinate of
the $k$th iterate. Because no coordinate is zero and all listed
coefficients are positive, substitution cannot cancel a monomial of
maximal total degree. The degree of a product of nonzero polynomials is
the sum of their degrees. Thus
$ d_i\(0\)= 1 #h(2em) d_i\(k + 1\)= max \{max_(j in L_i) d_j \( k \)  comma  max_(\(j comma l\)in Q_i) \( d_j \( k \) + d_l \( k \) \)\} comma  #h(1em) "(2)" $
with a maximum over an empty set interpreted as zero. The coordinate
recurrence preserves coordinatewise inequalities. Its first step is at
least the all-ones vector, so every $d_i\(k\)$ is positive and
nondecreasing.

If the degrees are bounded, each coordinate sequence reaches a maximum
integer $w_i$. There are finitely many coordinates; choose a common time
after all maxima have been achieved. Equation
(2) at that time gives the inequalities in
part 2 of Theorem~1. Conversely, a feasible weight vector
dominates the initial degrees and, inductively, every successive degree
vector.

Along every dependency edge the weight is nonincreasing in the direction
of the edge. On a quadratic edge this decrease is strict, since the
second input has positive weight. If such an edge lies in a strongly
connected component, the return path would imply the reverse weak
inequality, a contradiction.

Conversely suppose no quadratic edge is internal to a strongly connected
component. Let $R_i$ be the set of coordinates reachable from $i$,
including $i$, and put $r_i =\|R_i\|$. For every edge $i arrow.r j$,
$R_j subset.eq R_i$. For a quadratic edge, $i$ is not reachable from
$j$, hence inclusion is strict. In particular, for every quadratic pair
$\(j comma l\)in Q_i$,
$ 2^(r_j - 1) + 2^(r_l - 1) lt.eq 2 dot.op 2^(max\(r_j comma r_l\)- 1) lt.eq 2^(r_i - 1) . $
The analogous linear inequality follows from weak inclusion. The weights
$w_i = 2^(r_i - 1)$ are feasible, and $1 lt.eq r_i lt.eq n$. This proves
the stated upper bound. The formal proof uses the equivalent
rank-compression argument: from any feasible integer weights count the
number of coordinates of strictly smaller weight and replace each weight
by two to that power. The same strict/weak inequalities are retained,
and the largest exponent is at most $n - 1$.

= The baric realization and plenary condition
<the-baric-realization-and-plenary-condition>
Every map (1) is realized by a rational
nonassociative baric multiplication on $bb(Q) xor bb(Q)^n$. For
$z =\(s comma x\)$ and $z' =\(t comma y\)$ set the first coordinate of $z z'$ to
$s t$ and its $i$th weight-zero coordinate to
$ sum_(j in L_i) a_(i j) / 2\(s y_j + t x_j\)+ sum_(\(j comma l\)in Q_i) b_(i j l) / 2\(x_j y_l + y_j x_l\). $
This is symmetric and bilinear. The first projection is multiplicative,
$e =\(1 comma 0\)$ is an idempotent and $\(1 comma x\)^2 =\(1 comma F\(x\)\)$.
Consequently the model realizes the actual plenary powers in the
original indexing.

#block[
#strong[Theorem 2]. #emph[For this baric class, the conditions in
Theorem~1 are equivalent to the plenary train condition; in that
case $ sup_(k gt.eq 0) deg\(Phi^k\)lt.eq 2^(dim A - 2) . $]

] <thm:plenary>
#block[
#emph[Proof.] A monic relation of order $m > 0$ has the form
$ \(1 comma F^m\(x\)\)+ sum_(j = 0)^(m - 1) c_j\(1 comma F^j\(x\)\)= 0 #h(2em)\(x in bb(Q)^n\). $
Substituting $F^a\(x\)$ for $x$ gives the same recurrence at every time
$a$. Since $bb(Q)$ is infinite, equality of the polynomial functions is
equality of polynomials. Every later polynomial coordinate is therefore
a linear combination of those of the first $m$ iterates, and their
degrees are bounded.

Conversely, if all degrees are bounded by $D$, the vector-valued
polynomial maps $\(1 comma F^k\)$ lie in a finite-dimensional vector space of
coefficient arrays of degree at most $D$. Select a nontrivial dependence
among sufficiently many of these maps and divide by its highest nonzero
coefficient. It cannot have order zero, since the first map has weight
one. This yields the required monic relation on every weight-one input
and hence all plenary indices. Finally $dim A = n + 1$.~◻

]
The boundedness equivalence in this proof is the general
local-finiteness relation already established in #cite(<pz>, supplement: [Proposition 3.5]).
The additional conclusions here are its exact support-level test and the
sharp numerical bound in the indicated class.

= An extremal chain with exact principal rank
<an-extremal-chain-with-exact-principal-rank>
Use coordinates numbered $0 comma dots.h comma n - 1$ and define
$ F_0 = x_0 comma #h(2em) F_i = x_(i - 1)^2 #h(1em) \(1 lt.eq i < n\). $ There
are no quadratic internal edges. Direct induction gives
$ F_i^k = x_(max\(i - k comma 0\))^(2^(min\(k comma i\))) . #h(1em) "(3)" $ Thus for
$k gt.eq n - 1$, the last coordinate attains degree $2^(n - 1)$. The
corresponding plenary sequence has stabilized as a polynomial map by
that time.

The principal powers are different. Write $p_k\(x\)$ for the weight-zero
coordinates of the $\(k + 1\)$st principal power of $\(1 comma x\)$, with
$p_0 = x$. The actual polarized multiplication above gives
$ p_(k + 1 comma 0) = x_0 comma #h(2em) p_(k + 1 comma i) = x_(i - 1) p_(k comma i - 1) #h(1em) \(i gt.eq 1\). $
Hence the principal sequence stabilizes after $n - 1$ steps. It
satisfies the normalized identity $x^(n + 1) = x^n$ on weight one, which
homogenizes to $x^(n + 1) = omega\(x\)x^n$ on the whole baric algebra by
polynomial identity over $bb(Q)$.

To see that the principal rank is exactly $n + 1$, take the weight-one
element with every initial coordinate equal to two. The formula becomes
$ p_(k comma i) = 2^(min\(k comma i\)+ 1) . $ A monic principal train relation of
degree $m + 1 lt.eq n$ would give a dependence with last term $p_m$ and
earlier terms $p_k$, $k < m$. For $1 lt.eq m < n$, subtract coordinate
$m - 1$ from coordinate $m$. This linear functional vanishes on every
earlier term, but on $p_m$ its value is $2^(m + 1) - 2^m eq.not 0$. For
$m = 0$ the weight coordinate already rules out a zero relation.
Therefore no such relation exists.

#block[
#strong[Theorem 3]. #emph[For every $n gt.eq 1$ the extremal chain is
realized by a rational baric algebra with dimension and principal train
rank both $n + 1$. The maximal degree of its plenary iterates is
$2^(n - 1) = 2^("rank" - 2)$.]

]
This family proves sharpness in dimension and realizes the displayed
rank-dependent value on that family. It is not a rank-only upper bound
when dimension is arbitrary.

= Why nonnegativity matters
<why-nonnegativity-matters>
A quadratic self-loop $F\(x\)= x^2$ gives $F^k\(x\)= x^(2^k)$, an
unbounded sequence of degrees and hence no plenary train relation. The
opposite type of control uses signed coefficients. The following shear
is linearly conjugate, by $\(u comma v\)=\(x - y comma y\)$, to the $m = 2$ case
of the example in #cite(<pz>, supplement: [Question 9.3])\; it is a control, not a new shear
construction:
$ G\(x comma y\)= #scale(x: 120%, y: 120%)[$\($] x +\(x - y\)^2 comma med y +\(x - y\)^2 #scale(x: 120%, y: 120%)[$\)$] . $
The difference $x - y$ is invariant under $G$, so
$ G^k\(x comma y\)= #scale(x: 120%, y: 120%)[$\($] x + k\(x - y\)^2 comma med y + k\(x - y\)^2 #scale(x: 120%, y: 120%)[$\)$] . $
All iterates have degree at most two although the expanded support
contains quadratic self-dependencies. The graph test cannot simply be
applied to signed coefficients. This example does not contradict the
dimension-based bound in two variables.

= Formal verification
<formal-verification>
The terminal Lean statements are as follows.

- `PositiveQuadratic.original_9_3_``nonnegative`for the original monic
  plenary relation.

- `Support.bounded_iff_``noQuadraticCycle` and
  `System.monic_train_iff_``noQuadraticCycle` for the criterion.

- `PositiveQuadratic.sharp_with_exact_``principal_rank`for the
  extremal family.

The formal rational polynomial bridge uses actual `MvPolynomial`
support, total degree and substitution. The multiplication is the
explicit symmetric bilinear baric table above, and the indexing bridge
uses zero-based stored powers for the original positive indexing. Two
independent import audits, with 29 and 11 declarations, check the
15-module development using only the standard axioms of Lean. The pin is
Lean 4.38.0-rc2, Mathlib commit
`b7808c32e98265187e4a9da8ff7380cebbf94efc`.

The result is a restricted answer to Question 9.3. In particular, the
nonnegative coefficient, no-constant-term and nonzero-coordinate
hypotheses are essential to the stated recurrence argument. No
conclusion about all quadratic plenary maps is inferred.

#bibliography(("references.bib"))
