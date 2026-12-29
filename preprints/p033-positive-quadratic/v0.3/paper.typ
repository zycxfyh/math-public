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
  date: [29 December 2026, version 0.3],
  abstract-title: [Abstract],
  abstract: [For a quadratic polynomial map in $n >= 1$ rational variables with nonnegative coefficients, allowing constants and identically zero outputs, we characterize bounded degrees of its iterates by a live dependency graph obtained after polynomial support stabilizes. Boundedness is equivalent to the absence of a bonus edge internal to a strongly connected component of that graph. If bounded, every iterate has degree at most $2^(n-1)$, and the bound is attained. For the associated baric algebra, homogeneous principal train identities instead correspond to the absence of a quadratic cycle in the raw dependency graph; principal train implies plenary train, but the converse can fail with constants. For principal train rank $m$, the degree bound strengthens to $2^(min(n-1,m-2))$. The extremal chain has dimension and principal train rank $n+1$. The statements, the original homogeneous identity at zero weight, and the separating example are formally verified in Lean.],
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
rank-dependent value on that family. The next section establishes the rank-dependent upper bound for the entire stated class.

= A bound in terms of the principal train rank
<a-bound-in-terms-of-the-principal-train-rank>
The same support graph also controls principal powers, not just plenary
iterates. We retain the fixed-basis nonnegative coefficient hypotheses
of Equation (1), including the absence of constants and
the nonemptiness of every output support. The principal powers use the
multiplication already specified above: $x^1 = x$ and
$x^(a + 1) = x^a x$, with the original input held fixed.

#block[
*Theorem 4.* In the baric realization of Equation (1),
the following are equivalent:

+ The algebra has a principal train identity on weight-one elements.

+ The algebra has a homogeneous principal train identity on all
  elements.

+ The algebra has a plenary train identity on weight-one elements.

+ No quadratic dependency edge is internal to a strongly connected
  component.

If the principal train rank in the original positive-power indexing is
$m$, then
$ deg\(F^k\)lt.eq 2^(min\(n - 1 comma m - 2\)) #h(2em)\(k gt.eq 0\). $ In
particular $m gt.eq 2$ and the rank-only bound $2^(m - 2)$ does not
require any upper bound on the ambient dimension. The chain of the
preceding section attains the combined bound with $m = n + 1$.

]
#block[
#emph[Proof.] For a normalized input $\(1 comma x\)$, write its $\(k + 1\)$st
principal power as $\(1 comma P_k\(x\)\)$. By the explicit baric product,
$ P_(0 comma i) = x_i comma  #h(1em) P_(k + 1 comma i) = sum_(j in L_i) a_(i j) / 2\(P_(k comma j) + x_j\)+ sum_(\(j comma l\)in Q_i) b_(i j l) / 2\(P_(k comma j) x_l + x_j P_(k comma l)\). $
Every listed term has nonnegative coefficients, and each output is a
nonzero polynomial of positive degree at every step: this follows
inductively from the nonempty support and the initial variables. There
is no cancellation. For $p_i\(k\)= deg\(P_(k comma i)\)$ we get the exact
recurrence
$ p_i\(0\)= 1 comma  #h(1em) p_i\(k + 1\)= max \{max_(j in L_i) p_j \( k \)  comma  max_(\(j comma l\)in Q_i) \( 1 + max \( p_j \( k \)  comma  p_l \( k \) \) \)\} . #h(1em) "(4)" $
Here the linear contribution has degree $max\(p_j\(k\) comma 1\)= p_j\(k\)$.
As before, the recurrence is monotone in the degree vector and its first
step is at least one in every coordinate; consequently the sequences are
nondecreasing. Moreover $p_i\(k\)lt.eq k + 1$ by induction. This is a
different recurrence from the plenary one: its growth per multiplication
is at most one.

Suppose first that a monic principal identity has degree $m$ in
positive-power indexing. It has the normalized form
$ \(1 comma P_(m - 1)\(x\)\)+ sum_(a = 0)^(m - 2) c_a\(1 comma P_a\(x\)\)= 0 . $
The degree cannot be one because the only such monic identity would
assert that $\(1 comma x\)= 0$. Multiplying this equality by the fixed
initial element $\(1 comma x\)$ advances every principal-power index by one,
by bilinearity; repeating gives the shifted equality for every
nonnegative offset. No reassociation of products is used. Since the
field is $bb(Q)$, equality for every initial vector is equality of the
scalar coordinate polynomials. The shifted relations therefore express
every later coordinate in the linear span of the corresponding first
$m - 1$ coordinates. These first coordinates have degrees at most
$m - 1$, and hence $ p_i\(k\)lt.eq m - 1 #h(2em)\(i comma k\). $

More generally if the principal degrees are bounded, put
$b_i = max_k p_i\(k\)$. These maxima are attained and $b_i gt.eq 1$. At
a common sufficiently late time, all maxima have been reached. The
recurrence yields
$ b_j lt.eq b_i #h(1em) \(j in L_i\) comma #h(2em) 1 + max\(b_j comma b_l\)lt.eq b_i #h(1em) \(\(j comma l\)in Q_i\). $
Set $w_i = 2^(b_i - 1)$. These are feasible plenary weights: the first
inequality gives $w_j lt.eq w_i$\; the second gives
$w_j + w_l lt.eq 2^(max\(b_j comma b_l\)) lt.eq w_i$. The plenary degree
recurrence starting from the all-ones vector stays dominated by $w$. In
the rank-$m$ case $b_i lt.eq m - 1$, so $deg\(F^k\)lt.eq 2^(m - 2)$. The
dimension bound of Theorem 1 supplies the other bound
$2^(n - 1)$. Taking their minimum proves the claimed estimate.

Conversely a feasible plenary weight vector bounds the principal
recurrence as well. Indeed $w_i gt.eq 1$, and the quadratic inequality
$w_j + w_l lt.eq w_i$ implies $1 + max\(w_j comma w_l\)lt.eq w_i$. Induction
in Equation (4) bounds every
principal degree by the corresponding weight. Thus the principal degrees
are bounded if and only if the plenary weights are feasible,
equivalently if and only if the graph condition holds. All $\(1 comma P_k\)$
with bounded degree belong to a finite-dimensional space of rational
vector-valued polynomials. As in the plenary argument, finite linear
dependence gives a nontrivial relation valid for every initial vector.
Normalizing the highest nonzero coefficient produces a monic principal
identity, and its top degree is at least two because the weight of the
initial power is one. This proves the converse on the weight-one fibre.

It remains to check the equivalence of that normalized identity with the
full homogeneous one,
$ z^m + sum_(a = 1)^(m - 1) c_(a - 1) omega\(z\)^(m - a) z^a = 0 #h(2em)\(z in A\). #h(1em) "(5)" $
Restriction to weight one gives the previous relation. For any nonzero
weight $t = omega\(z\)$, write $z = t\(1 comma u\)$, where $u$ is the
normalized vector of its weight-zero coordinates. Bilinearity gives
$\(t y\)^a = t^a y^a$ by induction on the principal-power index. Thus
the left side of Equation (5) is $t^m$
times the normalized relation at $\(1 comma u\)$, so it vanishes.

For zero weight, fix the actual weight-zero coordinate vector $v$ and
form $z_t =\(t comma v\)$ with indeterminate rational parameter $t$. The
residual in Equation (5) is a vector of
univariate polynomials in $t$, computed using precisely the same finite
bilinear table over $bb(Q)\[t\]$. Evaluation commutes with its sums and
products, so at every nonzero rational $t$ each residual coordinate
vanishes by the preceding argument. A nonzero univariate polynomial over
$bb(Q)$ has only finitely many roots. Each residual polynomial is
consequently zero, and evaluation at $t = 0$ proves the remaining case.
This gives the full homogeneous identity without division at zero
weight. The sharp chain and its exact rank calculation complete the
proof of the theorem.~◻

]
For example, the quadratic self-loop $F\(x\)= x^2$ fails the principal
train condition as well as the plenary condition. On the other hand, the
chain satisfies its homogeneous relation even at weight zero:
$z^(n + 1) = 0$ when $omega\(z\)= 0$. Both assertions, and the sharp
rank and degree of the chain, are checked by the independent formal
import.

The use of powers of two as weights is classical: Abraham #cite(<abraham>),
particularly Section 3, studies the weights $2^(i - 1)$ and the
corresponding degree bound for triangular genetic transformations. A
related combinatorial viewpoint is the parallel word-production model of
Smith #cite(<smith>): a linear dependency can produce a letter, a quadratic
dependency two letters, with exact-depth expansion corresponding here to
maximal polynomial degree. General branching and mortality tests for
such systems are established there. The present statement identifies the
two distinct algebraic power recurrences with the same support
obstruction in this restricted nonnegative class, and derives the
explicit bound from the given principal train rank. Neither the general
signed problem nor an unrestricted boundedness algorithm is asserted
here.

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

= Constants, zero coordinates, and two cycle criteria

<sec:constants-zero>

The assumption that every coordinate is nonzero and has no constant term

can be removed from the degree bound. In this section the coefficients

are still nonnegative rational numbers, in the specified coordinate

system. The distinction between principal and plenary iteration must now

be made explicit.



Let $n = dim ker omega gt.eq 1$, and let

$ F_i\(x\)= c_i + sum_j l_(i j) x_j + sum_(j lt.eq h) q_(i j h) x_j x_h,#h(2em) c_i,l_(i j),q_(i j h) in bb(Q)_(gt.eq 0) . $

The convention for off-diagonal coefficients in the associated symmetric

bilinear product is polarization: an off-diagonal quadratic monomial

contributes half its coefficient in each orientation. We allow

$F_i = 0$. The corresponding baric product on $bb(Q) e xor bb(Q)^n$ is

determined by its weight-one square $\(e + x\)^2 = e + F\(x\)$. In

particular there is no assumption that $e^2 = e$. Write

$ P^(\(0\))\(x\)= x,#h(2em) P^(\(k + 1\))\(x\)= F\(P^(\(k\))\(x\)\) $

for the plenary coordinate iterates. A coordinate that is the zero

polynomial is assigned degree zero for the purpose of upper bounds.



== Support and degree stabilize at the Boolean level

<support-and-degree-stabilize-at-the-boolean-level>

For every $k$, define two nested sets

$ S_k = { i : P_i^(\(k\)) eq.not 0 },#h(2em) D_k = { i : deg P_i^(\(k\)) > 0 } . $

Because all coefficients are nonnegative, a summand survives

substitution precisely when each of its factors survives. A surviving

monomial has positive degree precisely when at least one of its factors

has positive degree. Constants contribute only to $S_k$. Thus

$\(S_(k + 1),D_(k + 1)\)$ is given by a monotone Boolean map of

$\(S_k,D_k\)$. Starting from $S_0 = D_0 = { 1,dots.h,n }$, this

sequence is decreasing.



The two statuses have useful separate stabilization times. First $S_k$

obeys its own autonomous monotone recurrence; it stabilizes after at

most $n -\|S\|$ steps, where $S$ is its limiting set. Remove the terms

containing factors outside $S$. They vanish identically after this time.

The remaining terms are evaluated only on surviving nonzero coordinates.

The positive-degree set now follows a second autonomous monotone

recurrence, namely the disjunction of the positive-degree statuses of

the factors of each remaining term. It stabilizes after at most

$\|S\|-\|D\|$ further steps, where $D subset.eq S$ is its limiting set.

Consequently there is a time $T$ such that

$ T lt.eq n -\|D\|,#h(2em) S_k = S,quad D_k = D quad\(k gt.eq T\). $

This argument concerns the polynomial supports, not the values at a

particular numerical initial point.



For $k gt.eq T$, coordinates outside $S$ vanish and coordinates in

$S without D$ are nonzero constants (possibly depending on $k$). Only

coordinates in $D$ contribute positive degrees. Form the #emph[live

dependency graph] on $D$ from the surviving terms. A linear dependence

induces a weak edge. A quadratic term with only one active factor is

also weak; its other factor is a nonzero constant. If both factors are

active, mark the dependency edges to both factors. We call such an edge

a bonus edge. A repeated factor contributes the same bonus condition,

with the degree doubled. A quadratic term with both factors inactive

contributes no positive-degree dependence. The direction of a dependency

edge is from the output coordinate to an input factor.



#block[

#strong[Theorem 5.] The plenary degrees are bounded if and only if the live

dependency graph has no directed cycle containing a bonus edge. If they

are bounded, then

$ deg P_i^(\(k\)) lt.eq 2^(n - 1) #h(2em) upright("for all ") i,k . $



]

#block[

#emph[Proof.] After time $T$, a weak edge gives the corresponding weak

inequality between the new output degree and the preceding input degree.

A bonus edge gives an inequality with an additional one, because its

other surviving input has positive degree. If a directed cycle contains

a bonus edge, compose these inequalities once around the cycle.

Traversing the same cycle repeatedly increases the degree by at least

one per traversal, which contradicts boundedness.



Conversely suppose that no such cycle exists. Within any strongly

connected component of the live graph all edges are weak. For each

active coordinate $i$, let $b_i$ be the maximum number of bonus edges on

a directed walk starting at $i$. It is finite, since a walk can leave a

strongly connected component only once, and it satisfies

$ 0 lt.eq b_i lt.eq\|D\|- 1,#h(2em) b_j lt.eq b_i med upright("on a weak edge"),#h(2em) b_j + 1 lt.eq b_i med upright("on a bonus edge") . $

If $D eq.not nothing$, set $w_i = 2^(T + b_i)$ for $i in D$, and assign

weight zero to inactive coordinates. Up to time $T$, ordinary

substitution of quadratic polynomials gives degree at most $2^T$. At

subsequent times the weights are preserved: a weak dependency does not

increase degree, and a surviving product of two active factors has

degree at most $ 2^(T + b_j) + 2^(T + b_h) lt.eq 2^(T + b_i) . $ The

remaining products have degree zero or the degree of only one active

factor. Thus every active degree is bounded by

$2^(T +\|D\|- 1) lt.eq 2^(n - 1)$. If $D = nothing$, all degrees are

zero after time $T lt.eq n$, and for $k < T$ the elementary bound

$2^k lt.eq 2^(n - 1)$ suffices.~◻



]

The theorem also characterizes the existence of a plenary monic identity

in this setting. A monic identity gives bounded degrees by repeated

substitution. In the other direction, bounded degrees put the coordinate

polynomial maps, together with their constant weight-one coordinate, in

one finite dimensional space of rational polynomial vectors. Linear

dependence yields a relation with a nonzero highest coefficient, which

can be normalized to one. This is a monic relation among the plenary

iterates; it is an identity of polynomial maps, not a recurrence

inferred from sampled points.



== Principal powers use a different dependency graph

<principal-powers-use-a-different-dependency-graph>

For principal powers write

$ \(e + x\)^(k + 1) = e + R^(\(k\))\(x\),#h(2em) R^(\(0\))\(x\)= x, $

where the exponent is the principal, successively multiplied power.

Polarizing the displayed quadratic table gives

$ R_i^(\(k + 1\)) = c_i + 1 / 2 sum_j l_(i j)\(x_j + R_j^(\(k\))\)+ sum_j q_(i j j) x_j R_j^(\(k\)) + 1 / 2 sum_(j < h) q_(i j h)\(x_j R_h^(\(k\)) + x_h R_j^(\(k\))\). $

The coefficients remain nonnegative. Define the #emph[raw dependency

graph] from every positive linear or quadratic coefficient of $F$,

independently of eventual plenary supports. Mark both input edges of

each positive quadratic coefficient as bonus edges. If desired, add a

weak self-loop at each vertex; these loops do not alter the property of

a directed cycle containing a bonus edge.



For a raw linear edge, the preceding principal degree is a lower bound

on the new output degree whenever its corresponding input coordinate is

nonzero. For a raw quadratic edge, multiplication by the fixed initial

variable adds one to a nonzero preceding degree. The distinction from

plenary powers is precisely that this fixed variable does not disappear

when some other coordinate becomes a constant or vanishes under repeated

squaring.



#block[

#strong[Theorem 6.] The baric algebra admits a homogeneous monic principal

train identity if and only if the raw graph has no directed cycle

containing a bonus edge. Moreover, if the algebra admits a principal

train identity of human degree $m$ (with $m gt.eq 2$), then its plenary

iterates obey

$ deg P_i^(\(k\)) lt.eq 2^(min\(n - 1,m - 2\)) #h(2em) upright("for every ") i,k . $

In particular a principal train identity always implies a plenary monic

identity in the fixed nonnegative table class.



]

#block[

#emph[Proof.] If a raw cycle contains a bonus edge, start with a nonzero

initial variable at a vertex of that cycle. Following the cycle in the

direction of the recurrence uses actual positive-coefficient linear

terms or multiplication by a fixed initial variable. There is no

cancellation. The successive nonzero polynomials obtained along this

walk increase their degrees by at least one in each traversal. The

principal degrees are therefore unbounded.



Suppose conversely that there is no raw cycle containing a bonus edge.

As in the previous proof, let $a_i$ be the maximum bonus count along a

raw directed walk starting at $i$. The bounds $1 + a_i$ are preserved by

the principal recurrence. Constants have degree zero, the fixed initial

variable has degree one, a linear contribution has degree at most

$1 + a_j$, and a quadratic contribution has degree at most

$2 + a_j lt.eq 1 + a_i$. A vanished summand cannot increase degree. This

proves bounded principal degrees. Finite dimensional polynomial-vector

dependence, with leading coefficient normalized to one, now gives a

monic relation for the weight-one principal powers.



To identify the latter with the original homogeneous baric definition,

homogenize the relation by the appropriate powers of $omega\(x\)$. At

nonzero weight this is valid by scaling, since the $j$-th principal

power is homogeneous of degree $j$. If $x$ has weight zero, consider the

difference polynomial at $x + t e$. It vanishes for every nonzero

rational $t$ and hence identically, including $t = 0$. The relation

therefore holds on the entire algebra, not just its weight-one

hyperplane.



Next assume an actual principal train identity of degree $m$. On the

weight-one hyperplane it expresses the $m$-th principal power by a

constant-coefficient combination of earlier powers. Multiplying this

identity successively by the fixed input expresses all subsequent

principal powers by the same finite family; associativity is not

required for this multiplication of principal powers. The polynomials in

that family have degrees at most $m - 1$, so every $R_i^(\(k\))$ has

degree at most $m - 1$. Set $ p_i = max_(k gt.eq 0) deg R_i^(\(k\)) . $

These maxima exist, $1 lt.eq p_i lt.eq m - 1$, and each is attained by a

nonzero polynomial. The exact positive coefficient recurrence gives

$p_j lt.eq p_i$ on a raw linear edge and $1 + p_j lt.eq p_i$ on every

raw quadratic edge, using an iterate attaining $p_j$. In particular

$w_i = 2^(p_i - 1)$ gives feasible weights for the original plenary

polynomial table: linear terms obey the weak weight inequality, and

every positive product has $w_j + w_h lt.eq w_i$. Constants have degree

zero and vanishing coordinates cause no difficulty. All $w_i$ are

between one and $2^(m - 2)$, so all plenary degrees are bounded by

$2^(m - 2)$. The dimension bound of Theorem 5 applies as

well, proving the asserted minimum of the two exponents.~◻



]

== The converse fails with constants

<the-converse-fails-with-constants>

Consider the nonnegative quadratic table in two coordinates

$ F\(x,y\)=\(x y,1\). $ The first plenary square is $\(x y,1\)$, and

every subsequent plenary square is exactly the same polynomial vector.

Thus a plenary monic relation holds and the highest degree is two. The

stable active set is ${ x }$  the dependence of the first coordinate on

$x$ is weak after $y$ has become the nonzero constant one.



In contrast, for principal powers the recurrence in the first coordinate

contains $1 / 2 y R_x^(\(k\))$, while the second coordinate is one after

the first multiplication. The first coordinate is nonzero, and this term

increases its degree by one at every step, with no cancellation. Hence

its principal degrees are unbounded. The raw graph contains a quadratic

self-dependency at the first coordinate. There is no homogeneous monic

principal train identity. This separates the two cycle criteria without

leaving the nonnegative rational table class. Zero coordinates are also

covered by the support proof; for example a table with outputs

$\(0,0,1\)$ has eventual empty positive-degree support. These are

independent boundaries of the preceding no-constant, nonzero-coordinate

equivalence, rather than exceptions to the dimension or rank bound.



The earlier sharp nonnegative triangular chain is literally a special

case of the present table class. Thus the dimension bound retains the

same sharp examples, and the rank-dependent upper bound has the same

equality examples with the corresponding principal train rank. The

extension uses no cancellation argument for signed coefficients.



== Formal scope and prior relations

<formal-scope-and-prior-relations>

The native support theorem is

`PositiveQuadratic.ConstantsCandidate.RawSystem.`

`polynomial_support_stabilization`. It supplies the actual polynomial

support sets and the time bound $T lt.eq n -\|D\|$. The native

`stable_bounded_iff` uses the live support under actual stabilization.

The terminal statements `plenary_monic_iff_live_noQuadraticCycle` and

`homogeneous_principal_iff_raw_noQuadraticCycle` are the two separate

equivalences; the latter includes the weight-zero homogeneous bridge.

The degree theorems are `original_plenary_dimension_bound` and

`original_rank_degree_bound`  the native homogeneous relation parameter

is one less than the human degree $m$. The latter theorem therefore has

native exponent $min\(n - 1,m_(upright(n a t i v e)) - 1\)$, exactly

the exponent in Theorem 6. The actual theorem

`homogeneous_principal_implies_plenary` and the example $F =\(x y,1\)$

formally separate implication from equivalence. The verified

zero-coordinate example and literal embedding of the preceding chain

provide additional controls.



The weighting method has precedents in the literature on linearization

of genetic algebras (Abraham #cite(<abraham>)), and monotone support propagation

and branching have related established occurrences in the theory of

parallel grammars (Smith #cite(<smith>)). The present result is the explicit

conjunction of the two different dependency criteria, the stabilization

bound and rank-sensitive estimate for the stated nonnegative baric

tables. It does not resolve the unrestricted signed case of Question 9.3

of Piontkovski--Zitan.



The extension is verified in ten native modules (including the two

Boolean support modules and the independent final audit), with 29

standard-axiom reports including 17 in the independent audit. The old

twenty modules are unchanged. The exact thirty-source proof is bound in

the accompanying artifact.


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
initial 15-module development. Five new modules verify exact principal degrees, monic equivalences and homogeneous transport; 29 axiom inspections including 17 in the new independent import use only the standard axioms of Lean. The new terminals are `System.homogeneous_rank_plenary_degree_bound`, `System.homogeneous_principal_iff_plenary`, `chain_homogeneous_sharp`, `chain_zero_weight_control` and `square_no_homogeneous_principal`. The pin is
Lean 4.38.0-rc2, Mathlib commit
`b7808c32e98265187e4a9da8ff7380cebbf94efc`.

The result is a restricted answer to Question 9.3. In particular, the
nonnegative coefficient hypothesis is essential to the degree recurrence. The initial no-constant-term and nonzero-coordinate equivalence is a special case of the distinct raw and live criteria proved above. No
conclusion about all quadratic plenary maps is inferred.

#bibliography(("references.bib"))
