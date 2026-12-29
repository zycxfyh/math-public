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
  title: [Geneticity of monogenic principal train algebras of rank at
most five with a square-zero hyperplane in the weight-zero ideal],
  date: [29 December 2026, version 0.1],
  abstract-title: [Abstract],
  abstract: [We establish Gonshor geneticity for finite-dimensional
commutative monogenic principal train algebras of rank at most five
whose weight-zero ideal contains a hyperplane (of codimension one in
that ideal) which is square-zero, stable under multiplication by a
generator and containing the square of that ideal. There is no
restriction on the dimension of the hyperplane. The key reduction is a
quartic identity in a one-parameter pencil of two endomorphisms. An
induction using the kernels of quadratic polynomials in the pencil gives
a simultaneous triangular flag, with one operator strictly triangular.
Scalar extension requires only five evaluation points, so the theorem
holds over all fields of characteristic different from two and three.
The proof is formalized in Lean, including the original bilinear
multiplication, the algebraic-closure extension and the existence of a
canonical basis.

],
  pagenumbering: "1",
  cols: 1,
  doc,
)


= Introduction
<introduction>
A baric algebra has a nonzero multiplicative linear weight
$omega : A arrow.r bb(K)$. We use principal powers $x^1 = x$ and
$x^(j + 1) = x^j x$, rather than associative powers. All algebras below
are finite-dimensional and commutative, with no associativity
assumption. Following Piontkovski and Zitan #cite(<pz>, supplement: [Definition 2.1]), a
principal train identity of degree $m$ is a monic identity
$ x^m + a_1 omega\(x\)x^(m - 1) + dots.h.c + a_(m - 1) omega\(x\)^(m - 1) x = 0 #h(2em)\(x in A\) comma  #h(1em) "(1)" $
and the train rank is the least such $m$. For $N = ker omega$,
geneticity in the sense of Gonshor means that an algebraic scalar
extension has an ordered basis $e comma c_1 comma dots.h comma c_d$ with the weight-one
vector $e$ in the original algebra, the $c_i$ of weight zero, and
$ e c_i in chevron.l c_i comma dots.h comma c_d chevron.r comma #h(2em) c_i c_j in chevron.l c_ell : ell > max\(i comma j\)chevron.r . #h(1em) "(2)" $
The remaining condition $e^2 - e in N$ follows from multiplicativity of
the weight. These rules are precisely the canonical-basis conditions in
#cite(<pz>, supplement: [Definition 2.2]).

Piontkovski and Zitan disprove Holgate's unrestricted assertion in
dimension five, using rank-six monogenic examples. Their Question 5.13
asks whether every rank-five monogenic principal train algebra over an
infinite field of characteristic different from two and three is
genetic. As summarized in their introduction, ranks two and three were
known to be special train, and the monogenic rank-four case was
established by López-Sánchez and Rodríguez Santa María #cite(<lsrs>). Their
Theorem A addresses a different invariant, namely dimension at most
four. The present criterion allows arbitrary finite dimension but
imposes an additional condition on the weight-zero multiplication.

#block[
#strong[Theorem 1]. #emph[Let $bb(K)$ be a field with $2 comma 3 eq.not 0$,
and let $\(A comma omega\)$ be a finite-dimensional commutative baric
algebra, generated as a nonassociative algebra by a weight-one element
$e$. Assume it has principal train rank at most five. Suppose there is a
hyperplane $W$ in the weight-zero ideal $N = ker omega$ such that
$ dim\(N\/W\)= 1 comma #h(2em) N^2 subset W comma #h(2em) W^2 = 0 comma #h(2em) e W subset W . $
Then $A times.o_(bb(K)) overline(bb(K))$ has a Gonshor canonical basis
whose first element is $e times.o 1$. In particular $A$ is genetic.]

] <thm:main>
Here $N^2$ is the span of products of pairs of weight-zero elements. The
hypotheses imply that $W$ is an ideal of $A$, but do not require
multiplication by $e$ on $W$ to be nilpotent. No hypothesis asserts that
all monogenic rank-five algebras possess such a hyperplane.

= A single polynomial identity for the pencil
<a-single-polynomial-identity-for-the-pencil>
Choose $n in N without W$. Then $A = bb(K) e xor bb(K) n xor W$, and
bilinearity gives a table of the form
$ e^2 = e + a n + d #h(1.5em) e n = epsilon.alt n + v #h(1.5em) e w = B w \
n^2 = w_0 #h(1.5em) n w = T w #h(1.5em) w w' = 0 comma  $ where
$a comma epsilon.alt in bb(K)$, $d comma v comma w_0 in W$, and
$T comma B in "End"_(bb(K)) W$. The coefficient $a$ is nonzero: if $a = 0$
the proper subspace $bb(K) e + W$ is a subalgebra containing $e$,
contradicting monogenicity.

Multiplication of a train identity by another copy of its argument pads
it to degree five. At weight zero it yields $\(n + w\)^5 = 0$. The table
gives
$ \(n + w\)^2 = w_0 + 2 T w comma #h(2em)\(n + w\)^5 = T^3 w_0 + 2 T^4 w . $
Subtract the instance $w = 0$. Since $2 eq.not 0$, it follows that
$ T^4 = 0 . #h(1em) "(3)" $

For a weight-one element $x$ put $M_x = L_x\|_N$ and $d\(x\)= x^2 - x$.
Consecutive principal-power differences satisfy
$x^(j + 1) - x^j = M_x^(j - 1) d\(x\)$ for $j gt.eq 1$. Thus the padded
degree-five identity yields a monic cubic $Q$ independent of $x$ such
that $Q\(M_x\)d\(x\)= 0$. This is the consecutive-difference reduction
of #cite(<pz>, supplement: [Lemma 3.4])\; the cubic is obtained simply by subtracting adjacent
coefficients and using the fact that the train polynomial vanishes at
one.

Modulo $W$, $M_e$ acts on $N\/W$ as $epsilon.alt$ and $d\(e\)$ has
coefficient $a$. Hence $a Q\(epsilon.alt\)= 0$. As $a eq.not 0$,
$ Q\(t\)=\(t - epsilon.alt\)P\(t\) comma #h(2em) P\(t\)= t^2 + b_1 t + b_0 . $
Write $x = e + beta n + w$ and
$ D_beta = B + beta T comma #h(2em) alpha_beta = a +\(2 epsilon.alt - 1\)beta . $
For every $y = u n + z in N$, the $n$ and $W$ coordinates of $M_x y$ are
respectively $epsilon.alt u$ and $u\(v + beta w_0 + T w\)+ D_beta z$.
The coordinates of $d\(x\)$ are
$ alpha_beta comma #h(2em) d + 2 beta v + beta^2 w_0 +\(2 D_beta - I\)w . $
After applying $M_x - epsilon.alt I$, the $n$-coordinate vanishes; on
$W$, $M_x$ acts by $D_beta$. Subtracting the resulting $P\(D_beta\)$
equation at $w = 0$ therefore gives, in the native endomorphism ring,
$ P\(D_beta\)[alpha_beta T + \( D_beta - epsilon.alt I \) \( 2 D_beta - I \)] = 0 #h(2em)\(beta in bb(K)\). #h(1em) "(4)" $
Only the degree-five identity and the multiplication table have been
used to obtain (3) and
(4).

= The common flag lemma
<the-common-flag-lemma>
#block[
#strong[Lemma 2]. #emph[Over an algebraically closed field of
characteristic different from two and three, suppose $T comma B in "End" W$,
$T^4 = 0$, $a eq.not 0$, and (4) holds for
fixed scalars $a comma epsilon.alt comma b_1 comma b_0$. There is a full flag
$0 = W_0 subset W_1 subset dots.h.c subset W_s = W$, $dim W_i = i$, with
$ B W_i subset W_i comma #h(2em) T W_i subset W_(i - 1) . $]

] <lem:flag>
#block[
#emph[Proof.] We first obtain a nonzero common eigenline annihilated by
$T$, using strong induction on the dimension of a nonzero $W$. Call
$beta$ generic when $alpha_beta eq.not 0$. The affine scalar function
$alpha$ has at most one zero and $0$ is generic. Put
$C_beta =\(D_beta - epsilon.alt I\)\(2 D_beta - I\)$.

If $P\(D_beta\)$ is injective for some generic $beta$, then
(4) implies $T = - C_beta\/alpha_beta$. In
particular $T$ commutes with $D_beta$, hence with $B$. The nonzero
kernel of the nilpotent operator $T$ is invariant under $B$ and contains
a $B$-eigenvector.

If no generic quadratic pencil operator is injective, but one,
$P\(D_beta\)$, is nonzero, its kernel $U$ is a proper nonzero subspace.
The kernel is invariant under $D_beta$. Because the two polynomials
$P\(D_beta\)$ and $C_beta$ commute, (4)
gives $P\(D_beta\)T z = 0$ for $z in U$. Thus both $T$ and
$B = D_beta - beta T$ preserve $U$. The restrictions inherit exactly
(3) and (4), with
unchanged scalars. The induction hypothesis on $U$ supplies the required
common eigenline.

In the remaining case $P\(D_beta\)= 0$ for every generic $beta$. The
point $0$ and at least two distinct nonzero generic points $b comma c$ from
${ 1 comma - 1 comma 2 }$ are available under the characteristic assumptions.
Subtraction from $P\(B\)= 0$ and division by $b comma c$ gives
$ B T + T B + b_1 T + b T^2 = 0 #h(2em) B T + T B + b_1 T + c T^2 = 0 . $
Consequently $T^2 = 0$ and $B T + T B + b_1 T = 0$. Again $B$ preserves
$ker T$, so a $B$-eigenline in it exists. This exhausts the three cases.

Finally, let $U$ be the resulting one-dimensional common invariant
subspace with $T U = 0$. Both identities descend to $W\/U$. Induction on
the quotient and inverse images of the quotient flag, preceded by
$0 subset U$, prove the full flag assertion. The zero-dimensional case
is empty.~◻

]
= Base change and the canonical basis
<base-change-and-the-canonical-basis>
The left side of (4) is a polynomial in
the scalar $beta$ of degree at most four, with coefficients in
$"End"_(bb(K)) W$. It is a polynomial with vector coefficients; no
commutativity between $T$ and $B$ is needed. The five values
$0 comma 1 comma - 1 comma 2 comma - 2$ are distinct in characteristic different from two
and three. Their evaluation equations imply that all five coefficients
vanish: the Vandermonde matrix is invertible. Equivalently, subtract the
values at opposite points to extract the odd terms, and add them to
extract the even terms. The denominators can be taken to be $2 comma 12 comma 24$.
This step proves the scalar-extension invariance even over a finite base
field, without assuming that arbitrary polynomial identities extend from
finite fields.

Choose a basis of $W$ and extend the table coefficients through
$bb(K) arrow.r.hook overline(bb(K))$. The multiplication is the bilinear
extension of the original one, and the resulting semilinear embedding is
injective, multiplicative, weight-preserving, spanning over
$overline(bb(K))$, and preserves the original dimension. The induced
$overline(bb(K))$-linear map
$A times.o_(bb(K)) overline(bb(K)) arrow.r X$ is surjective by spanning;
since both spaces have the same finite dimension, it is an isomorphism.
It respects multiplication by bilinearity and therefore realizes the
scalar extension as an algebra. The identities
(3) and (4) hold
on the extended endomorphism space. Applying Lemma~2 gives a
basis $w_1 comma dots.h comma w_s$ of the extended $W$ adapted to the ascending
flag; $B w_i$ lies in the span through $w_i$, while $T w_i$ lies in the
strictly earlier span.

Read the basis in the order $ e comma med n comma med w_s comma dots.h comma w_1 . $ The
table gives $e n in overline(bb(K)) n + W$ and $n^2 in W$. Products with
a weight-zero vector on $W$ are scalar multiples of $T\|_W$ because
$W^2 = 0$. Hence every such product moves strictly later in the
displayed order. Multiplication by $e$ is weakly triangular there.
Together with $e^2 - e in N$ these are precisely
(2), proving Theorem~1.

= Two controls and the original boundary
<two-controls-and-the-original-boundary>
#block[
#strong[Example 3]. #emph[Take the basis $e comma n comma p comma q comma r$, with
$omega\(e\)= 1$ and weight zero on the other vectors. Specify the
nonzero products
$ e^2 = e + n #h(1em) e n = p #h(1em) e p = q #h(1em) e q = q #h(1em) n^2 = r comma  $
and extend commutatively and bilinearly. Unspecified products are zero.
With $W = chevron.l p comma q comma r chevron.r$, the hypotheses on $W$ hold, and
$e$ generates the algebra by the displayed products. Direct expansion
gives $ x^5 - 2 omega\(x\)x^4 + omega\(x\)^2 x^3 = 0 . $ There is no
degree-four train identity because the $q$-coordinate of $e^4$ is one,
while that of its three preceding powers is zero. Thus the rank is
exactly five. The operator $B = L_e\|_W$ is not nilpotent, since
$B q = q eq.not 0$. This verifies that the argument does not depend on a
nilpotent $e$-multiplication pencil.]

]
The prior negative example $A_5\(0\)$ of #cite(<pz>, supplement: [Theorem 5.4]) has, on the
same basis, nonzero products
$ e^2 = e + n #h(1em) e n = p #h(1em) e p = q #h(1em) e q = r #h(1em) n q = p #h(1em) n r = - q . $
It obeys the same square-zero hyperplane geometry but has rank six. In
fact $L_n L_e\(p\)= p$, which is incompatible with a canonical flag, as
its weight-zero left factor would strictly advance that flag. These
rank-five and rank-six identities, rank-minimality witnesses, generation
and the non-genetic obstruction have exact formal controls.

= Formal statements
<formal-statements>
The final native statement is
`RankFiveCanonical.` #linebreak() `original_gonshor_after_algebraicClosure`. It
accepts an arbitrary finite-dimensional module over a field, with
multiplication represented as a bilinear map, a multiplicative linear
weight, a weight-one monogenic generator, the geometric splitting and
the original train identity of degree at most five. The result
constructs a multiplication on the official algebraic closure with an
injective, spanning, dimension-preserving semilinear embedding
preserving the weight, products and original generator, and an actual
`Module.Basis` satisfying the canonical-basis conditions. The internal
ascending order of its weight-zero vectors is reversed to obtain
(2). The 19-module development includes
a fresh import audit of 20 declarations and 11 exact algebraic controls.
The checked toolchain is Lean 4.38.0-rc2, Mathlib commit
`b7808c32e98265187e4a9da8ff7380cebbf94efc`. The audits report only the
standard foundational axioms of Lean.

The theorem answers the cited Question 5.13 for the class of algebras
satisfying the stated hyperplane hypotheses. The general question,
without those hypotheses, is not implied by this result.

#bibliography(("references.bib"))
