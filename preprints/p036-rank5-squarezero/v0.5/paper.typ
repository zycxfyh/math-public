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
  title: [Geneticity and plenary degree bounds for monogenic rank-five train algebras with stable square-zero ideals],
  date: [29 December 2026, version 0.5],
  abstract-title: [Abstract],
  abstract: [We establish Gonshor geneticity for finite-dimensional
commutative monogenic principal train algebras of rank at most five
whose weight-zero ideal contains a hyperplane (of codimension one in
that ideal) which is square-zero, stable under multiplication by a
generator and containing the square of that ideal. There is no
restriction on the dimension of the hyperplane. We also prove geneticity when the stable square-zero subspace containing the weight-zero products has dimension at most three, without prescribing its codimension. The proof excludes a Suttles operator pencil and constructs a common invariant flag using rank-one and three-dimensional nilpotent operator arguments. For the latter split class the plenary degrees are at most four over an algebraically closed field; for a one-dimensional quotient and a three-dimensional square-zero part, the sharper bound three is attained by a monogenic rational rank-five example. For arbitrary hyperplane dimension, all literal weight-one plenary polynomial degrees over the original ground field are bounded by four, and this bound is sharp for the stated class. Exact operator-word identities cover both distinct and repeated quadratic roots; a rational eight-dimensional monogenic rank-five example excludes cubic coordinates in every basis of the square-zero hyperplane. We further prove that degree three suffices whenever the hyperplane dimension is at most five, giving exact minimum dimension six for a quartic example (ambient dimension eight). The key reduction is a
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

= An obstruction in codimension two
<an-obstruction-in-codimension-two>
The preceding flag argument uses a one-dimensional quotient $N\/W$. The
following obstruction concerns a two-dimensional quotient and a specific
three-dimensional operator pencil. It does not imply that every pencil
in codimension two is triangularizable.

Assume split coordinates $A = bb(K) e xor U xor W$, with $N = U xor W$,
$dim U = 2$, and $N^2 subset W$, $W^2 = 0$, $e W subset W$. Write the
full multiplication table using $a in U$, $d in W$, $E in "End" U$,
$B in "End" W$, $C : U arrow.r W$, a linear map $T : U arrow.r "End" W$,
and the symmetric bilinear map $mu : U times U arrow.r W$:
$ e^2 = e + a + d comma #h(1em) e u = E u + C u comma #h(1em) e w = B w comma #h(1em) u v = mu\(u comma v\) comma #h(1em) u w = T_u w comma #h(1em) w w' = 0 . $
For a weight-one input $x = e + u + w$ put $D = B + T_u$ and
$alpha = a + 2 E u - u$. Then multiplication by $x$ on $N = U xor W$ has
the block form
$ M_x = mat(delim: "(", E, 0; C + mu\(u comma -\)+ T_(\(-\)) w, D) comma  $ and
$d\(x\)= x^2 - x$ has $U$-coordinate $alpha$ and $W$-coordinate
$d + 2 C u + mu\(u comma u\)+\(2 D - I\)w$. The same monic cubic
$Q\(t\)= t^3 + q_2 t^2 + q_1 t + q_0$ derived from the padded principal
train relation acts on $d\(x\)$. Subtract the $w = 0$ equation from the
arbitrary $w$ equation. The lower block of $M_x^j$ is a finite sum of
products of $D$ and $E$\; its part linear in $w$ is given by
$T_(E^i alpha)$. Thus the precise endomorphism identity is
$ 0 =  & Q\(D\)\(2 D - I\)+ D^2 T_alpha + D T_(E alpha) + T_(E^2 alpha)\
 & + q_2\(D T_alpha + T_(E alpha)\)+ q_1 T_alpha . #h(1em) "(5)" $ In
particular, the maps $C$ and $mu$ have disappeared. The operator
identity descends along any common invariant subspace and quotient for
$B$ and all $T_u$, since every constituent endomorphism descends, with
the same $E comma a comma q_2 comma q_1 comma q_0$. Here $E$ acts on $U$, not on the
subquotient of $W$.

#block[
*Theorem 4 (Exclusion of a Suttles subquotient).* Suppose $2 comma 3 eq.not 0$ in $bb(K)$, the above split
algebra is generated by $e$, and it has principal train rank at most
five. There is no common invariant subquotient of $W$ for $B$ and all
$T_u$ having dimension three and, in suitable coordinates $u =\(x comma y\)$
on $U$, the action
$ T_(\(x comma y\)) = S\(x comma y\):= mat(delim: "(", 0, x, 0; y, 0, - x; 0, y, 0) . $

]
#block[
#emph[Proof.] Work on a hypothetical subquotient and denote its induced
operators by $B comma T$. They obey (5). The
displayed matrix pencil has $X^3 = 0$ for $X = T_u$, as direct
multiplication shows. Replace $u$ by $t u$ in
(5). Then $D = B + t X$ and
$T_alpha = T_a + t\(2 T_(E u) - X\)$\; the two other terms involving
$E alpha comma E^2 alpha$ are also affine in $t$. Because $X^3 = 0$, the
polynomial $Q\(B + t X\)$ has degree at most two in $t$, with quadratic
coefficient $B X^2 + X B X + X^2 B + q_2 X^2$. The coefficient of $t^3$
in (5) is therefore
$ 2\(X^2 B X + X B X^2 + X^2 T_(E u)\). $ It is zero, for example by
evaluating at $0 comma plus.minus 1 comma plus.minus 2$ and extracting
coefficients as above. Dividing by two yields the necessary identity
$ X^2 B X + X B X^2 + X^2 T_(E u) = 0 . #h(1em) "(6)" $

Write $E =\(E_(i j)\)_(i comma j = 0)^1$ and $B =\(B_(i j)\)_(i comma j = 0)^2$,
with zero-based indices. At $u =\(1 comma 0\)$, the $\(1 comma 2\)$ and $\(0 comma 1\)$
entries of (6) give
$B_20 = 0$ and $- B_20 - E_10 = 0$. At $u =\(0 comma 1\)$, the $\(1 comma 0\)$ and
$\(2 comma 1\)$ entries give $B_02 = 0$ and $B_02 + E_01 = 0$. At
$u =\(1 comma 1\)$, the $\(1 comma 0\)$ and $\(0 comma 1\)$ entries give
$ b = 0 comma #h(2em) b + E_00 + E_01 - E_10 - E_11 = 0 comma #h(2em) b = B_00 + B_02 - B_20 - B_22 . $
Consequently $E_10 = E_01 = 0$ and $E_00 = E_11$, so $E$ is scalar. But
then $bb(K) e xor bb(K) a xor W$ is a subalgebra containing $e$: modulo
$W$, all products of vectors from $U$ vanish, $e^2 - e$ contributes $a$,
and the $e$-action preserves $bb(K) a$. Since $dim U = 2$, this is a
proper subalgebra, contradicting the assumed generation. The subquotient
is excluded.~◻

]
The terminology comes from the classical five-dimensional nilalgebra of
Suttles, as described in Abraham #cite(<abraham>) and Piontkovski--Zitan
#cite(<pz>, supplement: [Proposition 5.2]). The weight-zero multiplication in that example is
not nilpotent despite the nilpotent pencil on its square-zero part. The
present assertion excludes the displayed pencil under the additional
rank-five and monogenicity hypotheses, even when it appears only on a
common invariant subquotient. It does not classify all codimension-two
pencils.

The exact native statement is
`RankFiveSuttlesOriginal.``no_suttles_subquotient`. Its input is the
complete split bilinear multiplication formula on
$bb(K) xor bb(K)^2 xor W$, actual monogenicity and rank at most five,
with explicit injective and surjective linear intertwining maps for the
subquotient. The split coordinates are part of the native input, rather
than an independently formalized transport theorem from an arbitrary
ambient algebra. The six-module increment, including an independent
import, establishes 29 standard-axiom reports and two matrix controls.

= The complementary small-ideal theorem
<the-complementary-small-ideal-theorem>
A different argument removes the restriction on the quotient in
Theorem 1, provided the square-zero ideal itself is small.

#block[
*Theorem 5.* Let $bb(K)$, $A$, $omega$, and the weight-one monogenic
generator $e$ satisfy the field, finiteness, commutativity, baric and
rank hypotheses of Theorem 1. Suppose that there is a subspace
$W subset N = ker omega$ with
$ dim W lt.eq 3 comma #h(2em) N^2 subset W comma #h(1em) W^2 = 0 comma #h(1em) e W subset W . $
Then $A times.o_(bb(K)) overline(bb(K))$ has a Gonshor canonical basis
beginning with the original generator. There is no prescribed
codimension of $W$ in $N$.

]
== Cyclic quotient and the operator identities
<cyclic-quotient-and-the-operator-identities>
Choose an arbitrary complement $U$ to $W$ in $N$. The full bilinear
table and notation of the preceding section apply, now with $U$ of
arbitrary dimension. In particular, $alpha = a +\(2 E - I\)u$,
$D = B + T_u$, and the operator identity (5)
holds. The weight-zero degree-five relation applied to $u + w$ and to
$u$ and subtracted gives $2 T_u^4 w = 0$, hence
$ T_u^4 = 0 #h(2em)\(u in U\). $ This uses the actual powers: the
contribution of $w$ to the square is $2 T_u w$, and each following
multiplication applies $T_u$ on $W$.

Project the cubic consecutive-difference identity at $x = e$ onto $U$.
It gives $Q\(E\)a = 0$. Thus $chevron.l a comma E a comma E^2 a chevron.r$ is
$E$-invariant. In the quotient algebra $A\/W$, the subspace generated by
the weight-one element is contained in
$bb(K) e + chevron.l a comma E a comma E^2 a chevron.r$ (using the images of the
named vectors). Monogenicity therefore forces
$ U = chevron.l a comma E a comma E^2 a chevron.r . #h(1em) "(7)" $ In particular
$Q\(E\)= 0$ on $U$. The key point is that no cyclicity hypothesis on the
quotient has been added: it follows from the original generation and
train relations.

We first work over an algebraically closed field. We seek a complete
ascending flag of $W$ preserved by $B$ and strictly lowered by every
$T_u$. Afterward an ordinary $E$-invariant flag of $U$ can be appended.

== The square-zero pencil case
<the-square-zero-pencil-case>
If $T_u^2 = 0$ for every $u$, then $"im" T_u subset ker T_u$ and
$dim W lt.eq 3$ imply $"rank" T_u lt.eq 1$. The following argument for
this rank-one case works in arbitrary dimension under the rank-one
hypothesis and the same operator identities.

Write a nonzero rank-one operator as $z phi$, meaning
$v mapsto phi\(v\)z$. A linear space of operators of rank at most one
either has a common image line or annihilates the kernel of one nonzero
functional. Indeed for two rank-one operators with independent image
vectors, their sum has rank at most one only if the two functionals are
proportional: otherwise restricting the sum to two vectors on which
their values are independent gives rank two. Fixing one such pair and
comparing every other operator to one of its two members proves the
dichotomy. Nilpotency also gives $phi\(z\)= 0$ for each nonzero tensor.

If the whole pencil is zero, take any eigenline of $B$ in nonzero $W$.
Otherwise in the common-image case choose its nonzero image generator
$z$. All $T_v$ kill $z$, by nilpotency. For every $u$ write
$T_u = z phi_u$. In the common-functional case choose a nonzero member
$T_(u_0) = z phi$ of the pencil. Then $z in ker phi$ and again all $T_v$
kill $z$.

In either case, set
$ f\(t\)= Q\(t\)\(2 t - 1\)= 2 t^4 +\(2 q_2 - 1\)t^3 +\(2 q_1 - q_2\)t^2 +\(2 q_0 - q_1\)t - q_0 . $
When acting on $z$, all additional terms of
(5) vanish, so $f\(B + T_u\)z = 0$ for every
$u$. For a tensor $T_u = z psi$ with $psi\(z\)= 0$, let
$D_t = B + t z psi$. With $rho_j = psi\(B^j z\)$, direct iteration gives
$ D_t z & = B z comma \
D_t^2 z & = B^2 z + t rho_1 z comma \
D_t^3 z & = B^3 z + t\(rho_1 B z + rho_2 z\) comma \
D_t^4 z & = B^4 z + t\(rho_1 B^2 z + rho_2 B z + rho_3 z\)+ t^2 rho_1^2 z . $
The quadratic coefficient of $f\(D_t\)z = 0$ is $2 rho_1^2 z$.
Evaluation at $t = 0 comma plus.minus 1$ extracts the coefficients, since
$2 eq.not 0$. Thus $rho_1 = 0$. The linear coefficient then reads
$ 2 rho_2 B z + #scale(x: 120%, y: 120%)[$\($] 2 rho_3 +\(2 q_2 - 1\)rho_2 #scale(x: 120%, y: 120%)[$\)$] z = 0 . $
Applying $psi B$ gives $2 rho_2^2 = 0$, so $rho_2 = 0$\; the vector
equality then gives $rho_3 = 0$. The constant coefficient is
$f\(B\)z = 0$\; its leading coefficient is two, so
$ V_z = chevron.l z comma B z comma B^2 z comma B^3 z chevron.r $ is $B$-invariant. It
is contained in $ker psi$. In the common-image case apply this reasoning
to every functional $phi_u$, and in the common-functional case apply it
to the single chosen nonzero member $z phi$. In both cases $V_z$ is a
nonzero $B$-invariant subspace annihilated by the entire pencil. Since
the field is algebraically closed, $B\|_(V_z)$ has an eigenline, giving
the first desired flag step. Pass to the quotient by this line. The
identities descend, and every induced pencil member still has rank at
most one. Induction in the dimension and preimages of the quotient flag
produce the claimed full flag of $W$.

== The regular three-dimensional pencil case
<the-regular-three-dimensional-pencil-case>
It remains to consider a member $T_(u_0)$ with $T_(u_0)^2 eq.not 0$.
Since $T_u^4 = 0$ and $dim W lt.eq 3$, every $T_u^3 = 0$\; now
$dim W = 3$. A Jordan chain supplies a basis in which
$ J = T_(u_0) = mat(delim: "(", 0, 1, 0; 0, 0, 1; 0, 0, 0) . $ We give
the elementary classification needed here, avoiding any classification
of all nilpotent algebras. Nilpotent matrix spaces and
triangularizability have an established literature, including Mathes,
Omladić and Radjavi #cite(<mor>)\; the entry calculations below are specific to
the required cube-zero pencil.

For the linear space of cube-zero matrices containing $J$, each member
$X$ satisfies $J^2 X + J X J + X J^2 = 0$ and
$J X^2 + X J X + X^2 J = 0$ by expanding $\(J plus.minus X\)^3 = 0$ and
using $2 eq.not 0$. With entries numbered $0 comma 1 comma 2$, the first identity
gives $X_20 = 0$, $X_21 = - X_10$, and $X_00 + X_11 + X_22 = 0$. If
every $X_10 = 0$, all matrices are upper triangular and their cube-zero
diagonal entries are zero. Otherwise choose $X$ with
$f_0 = X_10 eq.not 0$. The $\(0 comma 0\)$ entry of the second mixed identity
gives $f_0\(2 X_00 + X_11\)= 0$, hence $X_00 = X_22$. Conjugation by
$ P = I + s J comma #h(2em) s = - X_00\/f_0 $ fixes $J$, makes the new
$\(0 comma 0\)$ entry of $X$ zero, and does not change its $\(1 comma 0\)$ entry.
The resulting corresponding matrix has the form
$mat(delim: "(", 0, b, c; f_0, 0, g; 0, - f_0, 0)$. The $\(1 comma 0\)$ and
$\(0 comma 0\)$ entries of its cube force $b = g$ and $c = 0$. Thus the
transformed linear space contains both $J$ and
$ L = mat(delim: "(", 0, 0, 0; 1, 0, 0; 0, - 1, 0) . $ For an arbitrary
member $Y$, the same mixed identities with $J$ and $L$ give $Y_20 = 0$,
$Y_21 = - Y_10$, $Y_02 = 0$, $Y_01 = Y_12$, and zero trace. If $Y_10$ is
zero, use $Y + L$ in the equal-diagonal calculation; otherwise use $Y$
directly. It follows that $Y_00 = Y_22$ and $Y_11 = - 2 Y_00$. The
$\(0 comma 0\)$ cube entry is then $Y_00^3$, so $Y_00 = 0$. This proves that
the non-triangular space is precisely $chevron.l J comma L chevron.r$, up to
the single common conjugation. A diagonal sign change converts its
pencil to the Suttles pencil displayed in the preceding section.

The non-triangular possibility is excluded even though $U$ need not
itself have dimension two. In that possibility there is a surjective
linear parameter map $ell : U arrow.r bb(K)^2$ with
$T_u = S\(ell\(u\)\)$. The cubic coefficient
(6) applies to every $u$,
since $T_u^3 = 0$ and (5) holds. Choose
$u_1 comma u_2$ with $ell\(u_1\)=\(1 comma 0\)$, $ell\(u_2\)=\(0 comma 1\)$. The same
three matrix tests as in the obstruction theorem yield
$ ell\(E u_1\)_2 = 0 comma #h(1em) ell\(E u_2\)_1 = 0 comma #h(1em) ell\(E u_1\)_1 = ell\(E u_2\)_2 . $
For $v in ker ell$, use the first two tests with $u_1 + v$ and
$u_2 + v$\; by linearity they give $ell\(E v\)= 0$. Decomposing
arbitrary $u$ along those two representatives and the kernel now gives
$ell E = lambda ell$ for some scalar $lambda$. But
(7) implies that the image of $ell$ is
spanned by $ell\(a\) comma lambda ell\(a\) comma lambda^2 ell\(a\)$, contradicting
its dimension two.

Thus every $T_u$ is strictly upper triangular in the same basis where
$T_(u_0) = J$. We still need $B$ to preserve the first basis line. The
cubic coefficient at $u_0$ is $J^2 B J + J B J^2 + J^2 T_(E u_0) = 0$.
Its $\(0 comma 1\)$ and $\(0 comma 2\)$ entries give $B_20 = 0$ and
$B_21 = - B_10$. Suppose $B_10 eq.not 0$. Set
$ R = B^2 T_a + B T_(E a) + T_(E^2 a) + q_2\(B T_a + T_(E a)\)+ q_1 T_a . $
The identity at $u = 0$ reads $f\(B\)+ R = 0$. Since all the $T$
matrices have first column zero, $f\(B\)$ kills the first basis vector
$v$. It commutes with $B$, so it also kills $B v$ and $B^2 v$. These
three vectors span the space: the second coordinate of $B v$ is $B_10$,
and the third coordinate of $B^2 v$ is $- B_10^2$, both nonzero. Hence
$f\(B\)= 0$ and $R = 0$. The $\(2 comma 1\) comma \(1 comma 1\) comma \(0 comma 1\)$ entries of
$R = 0$, taken in this order, give
$ \(T_a\)_01 =\(T_(E a)\)_01 =\(T_(E^2 a)\)_01 = 0 . $ Indeed the first
has coefficient $- B_10^2$ on the first unknown, the next has $B_10$ on
the second after the first vanishes, and the last has coefficient one on
the third. By (7), $\(T_u\)_01$ would then
vanish for every $u$, contradicting $T_(u_0) = J$. Consequently
$B_10 = 0$ and the first line is preserved by $B$ and killed by all
$T_u$. Its quotient has dimension at most two, so the nilpotent induced
pencil is square-zero and the previous rank-one flag argument applies.

== Assembling the native genetic basis
<assembling-the-native-genetic-basis>
In both cases there is a complete flag of $W$ preserved by $B$ and
strictly lowered by $T_u$. Since the field is algebraically closed, $E$
preserves a complete flag of $U$ (take an eigenline and then iterate on
quotients). Append its preimages in $N$ to the flag of $W$. On the
appended steps multiplication by an element of $N$ has image contained
in $W$, by $N^2 subset W$. Multiplication by $e$ preserves the combined
flag, by the block table. Each step adds one independent vector.
Choosing such vectors and reversing their ascending order therefore
gives exactly the canonical-basis conditions
(2), beginning with the chosen $e$.

For a general ground field, the same proof may be applied over
$overline(bb(K))$ once the structural hypotheses and train identity are
transported. Extend the structure constants in any ground-field basis by
the embedding $bb(K) arrow.r.hook overline(bb(K))$. The resulting
bilinear operation on $overline(bb(K))^(dim A)$ is an actual scalar
extension, with an injective semilinear map from $A$ whose image spans
and whose ambient dimension equals $dim A$. It preserves multiplication
and weight. Extend $W$ by taking the span of its embedded vectors; it
remains inside the weight-zero ideal, its dimension is at most
$dim_(bb(K)) W$, and the square-zero, stability and $N^2$ containment
relations extend by bilinearity. Here the extended weight-zero ideal is
the span of embedded weight-zero vectors, as follows from the original
direct decomposition $A = bb(K) e xor N$ and $omega\(e\)= 1$.
Monogenicity survives: the generated subalgebra over $overline(bb(K))$
contains the embedded original generated algebra, hence contains its
whole span.

There is a finite-field issue with transporting a polynomial identity
from its values, which must not be ignored. The padded train relation is
homogeneous of degree five in all coordinates of $x$: its $a$th-power
term has weight exponent $5 - a$, and principal powers are homogeneous
by bilinearity. Each coordinate is thus a homogeneous scalar polynomial
of degree five. Over an infinite field it is the zero polynomial if it
vanishes on every point. Over a finite field of order $q gt.eq 5$ the
same holds in this particular homogeneous degree. A polynomial of total
degree at most five with degree strictly less than $q$ in each variable
is determined by its values. If $q = 5$, the only monomials of
homogeneous degree five violating this condition are the pure fifth
powers; reducing each $x_i^5$ to $x_i$ on field points gives distinct
degree-one monomials, which cannot cancel any of the other homogeneous
degree-five terms. Hence vanishing still implies all coefficients zero.
The characteristic hypotheses ensure at least five distinct field
elements, and this includes the boundary field $bb(F)_5$. Thus the
actual homogeneous rank-five identity, in coefficient form, extends to
$overline(bb(K))$. Applying the algebraically closed case proves
Theorem 5. These steps are verified by the five native
arbitrary-ground-field extension modules using the Mathlib homogeneous
polynomial vanishing theorem. The degree-six polynomial $x^5 y - x y^5$,
nonzero but zero at all $bb(F)_5$ points, is a negative control for
extending the finite-field reasoning without a degree condition.

= A degree bound for the signed split squaring map
<a-degree-bound-for-the-signed-split-squaring-map>
The flag on $W$ also gives a numerical consequence about plenary
degrees, even when the structure constants have arbitrary signs. The
original companion paper #cite(<companion>, supplement: [Question 9.3]) asks for a bound in
terms of the dimension and principal train rank. Here the small-ideal
theorem gives a restricted bound independent of the dimension of $U$.

#block[
*Theorem 6.* In a split algebra $A = bb(K) e xor U xor W$ with
the bilinear table above, suppose $bb(K)$ is algebraically closed of
characteristic different from two and three, $dim W lt.eq 3$, $e$
generates and the principal train rank is at most five. There exist
bases of $U comma W$ in which every polynomial coordinate of the weight-one
plenary iteration has total degree at most four. More generally,
whenever a complete flag of a $w$-dimensional $W$ is preserved by $B$
and strictly lowered by all $T_u$, the bound in the corresponding flag
basis is $w + 1$.

]
#block[
#emph[Proof.] Repeated squaring on weight one is the polynomial
recurrence
$ \(u comma v\)mapsto #scale(x: 120%, y: 120%)[$\($] a + 2 E u comma med d + 2 C u + mu\(u comma u\)+ 2 B v + 2 T_u v #scale(x: 120%, y: 120%)[$\)$] . $
The quotient coordinates of $u$ remain affine and thus have degree at
most one. Take the ascending flag basis of $W$, numbered
$0 comma dots.h comma w - 1$. In that basis, output coordinate $i$ of $B v$ only
involves input coordinates $j gt.eq i$, and output coordinate $i$ of
$T_u v$ only involves $j > i$. Assign to each quotient variable weight
one and to $v_i$ weight $w + 1 - i$. Every monomial of the recurrence
has weighted degree no greater than its output weight: the terms in $u$
have degree at most two, $B$ has weak triangular dependencies, and each
bilinear term uses one quotient variable plus a strictly smaller weight
on $W$. Starting with identity coordinates, induction bounds the actual
degree of every iterated coordinate by its weight. No nonnegativity is
needed for this upper bound. The maximum weight is $w + 1$ if $W$ is
nonzero, and the affine quotient alone has bound one.
Theorem 5, in its algebraically closed split flag form,
gives $w lt.eq 3$ in the stated application.~◻

]
The exponential-weight technique has classical precedent for triangular
genetic maps in Abraham #cite(<abrahamlinear>). The bound here uses the stronger
absence of products of two $W$ variables and the affine quotient. The
auxiliary recurrence control
$ u' = u comma #h(2em) v'_2 = u^2 comma #h(2em) v'_1 = u v_2 comma #h(2em) v'_0 = u v_1 $
on three $W$ coordinates has $v_0^(\(3\)) = u^4$. This shows that the
generic flag recurrence bound cannot be reduced to three without
additional hypotheses. It is not a sharpness claim for monogenic
rank-five algebras: monogenicity of this recurrence control is not
established. The native degree-bound theorem has the explicit split and
algebraically closed field hypotheses, and uses actual polynomial
coordinates whose evaluations coincide with the repeated native square.
The arbitrary-ground-field geneticity theorem of the preceding section
is a separate formal statement, not an implicit extension of those
degree-bound premises.

= The sharp degree-three refinement for the one-dimensional quotient
<the-sharp-degree-three-refinement-for-the-one-dimensional-quotient>
The generic flag bound four can be improved when $N\/W$ is
one-dimensional and $W$ has dimension exactly three.

#block[
*Theorem 7.* Assume the split one-dimensional quotient table of
Theorem 1 over an algebraically closed field of characteristic
different from two and three, and suppose $dim W = 3$. If $e$ generates
and the principal train rank is at most five, then $T^2 w_0 = 0$ and, in
a suitable flag basis, all weight-one plenary coordinates have degree at
most three. The bound is attained by a rational five-dimensional
monogenic algebra of exact principal rank five.

]
#block[
#emph[Proof.] By the proved flag theorem $T^3 = 0$. Suppose
$T^2 w_0 eq.not 0$. Replace $n$ by the generator defect
$e^2 - e = a n + d$. This is a valid new quotient lift because
$a eq.not 0$. The new table has $a = 1 comma d = 0$\; its new operator and
square are $a T$ and $a^2 w_0 + 2 a T d$. Consequently their double
action is $a^4 T^2 w_0 eq.not 0$. Thus, renaming the normalized data,
the orbit basis $\(w_0 comma T w_0 comma T^2 w_0\)$ exists. In that basis $T$ is
the lower shift, and the full flag shows that $B$ preserves $ker T$ and
$ker T^2$, so $B$ is lower triangular. Write its diagonal as
$b_1 comma b_2 comma b_3$, and lower entries as $ell comma m comma t$ in positions
$\(2 comma 1\) comma \(3 comma 2\) comma \(3 comma 1\)$. Write $v =\(a_1 comma a_2 comma a_3\)$ for the $W$
part of $e n$ and $beta$ for the quotient coordinate of a weight-one
element. Set $r = ell + beta$, $s = m + beta$,
$alpha = 1 +\(2 epsilon.alt - 1\)beta$, and
$c_i =\(b_i - epsilon.alt\)\(2 b_i - 1\)$. In this basis
$D = B + beta T$ is lower triangular with lower entries $r comma s comma t$.

By the scalar root factorization
$Q\(lambda\)=\(lambda - epsilon.alt\)P\(lambda\)$ already used in the
one-dimensional quotient argument, with $P$ monic quadratic, the actual
cubic defect relation gives $ P\(D\)Y = 0 comma  $ where $Y$ is the $W$
component of $\(M_x - epsilon.alt I\)d\(x\)$. Both $Y$ and this equality
can be treated as polynomials in $beta$ over the infinite algebraically
closed field. For $w =\(w_1 comma w_2 comma w_3\)$, the three components of $Y$
are given directly by the normalized multiplication table. We only need
$Y_1$ and the effects of changing each $w_i$:
$ Y_1 = a_1 + beta\(1 +\(2 b_1 - 1\)a_1\)+ beta^2\(b_1 + epsilon.alt - 1\)+ c_1 w_1 . $
At $w = 0$ this is not the zero polynomial: a vanishing constant
coefficient forces $a_1 = 0$, leaving linear coefficient one. The first
row of $P\(D\)Y = 0$ therefore gives $P\(b_1\)= 0$. Let
$z =\(D - b_1 I\)Y$. Its first coordinate is zero and the second is
$z_2 = r Y_1 +\(b_2 - b_1\)Y_2$. If $b_2 = b_1$ then at $w = 0$ this is
nonzero. Otherwise the differences of $z_2$ between $w = 0$ and adding
one in coordinates two and one, respectively, are
$ \(b_2 - b_1\)c_2 comma #h(2em) r c_2 +\(b_2 - b_1\)alpha . $ They cannot
both vanish because $alpha$ has constant coefficient one. Thus $z_2$ is
nonzero for at least one fixed choice of $w$. Factoring out the first
root, the second row of $\(D + p + b_1 I\)z = 0$, where
$P\(X\)= X^2 + p X + q$, gives $b_2 + p + b_1 = 0$. This includes
coincident roots: the second factor is exactly $D - b_2 I$. Hence
$\(D - b_2 I\)z = 0$ for every $w$.

Its third coordinate is
$ H = g_1 Y_1 + g_2 Y_2 + g_3 Y_3 comma #h(2em) g_1 = r s + t\(b_3 - b_2\) comma #h(1em) g_2 = s\(b_3 - b_1\) comma #h(1em) g_3 =\(b_3 - b_1\)\(b_3 - b_2\). $
The differences of $H$ on adding one in coordinates three, two, and one,
respectively, to $w = 0$ are
$ c_3 g_3 comma #h(2em) alpha g_3 + c_3 g_2 comma #h(2em) alpha g_2 + c_3 g_1 . $
If $c_3 eq.not 0$, their vanishing implies successively
$g_3 = g_2 = g_1 = 0$, impossible because $g_1$ is monic quadratic in
$beta$. If $c_3 = 0$, their vanishing yields $g_3 = g_2 = 0$ since
$alpha eq.not 0$\; then $H$ at $w = 0$ is $g_1 Y_1 eq.not 0$. This
contradiction proves the required $T^2 w_0 = 0$.

In an ascending flag basis for $W$, the only route by which a term of
degree four can arise is the quadratic source in coordinate two followed
by the two strict consecutive bilinear steps $2 arrow.r 1 arrow.r 0$,
numbering coordinates $0 comma 1 comma 2$. The product of their three coefficients
is a scalar multiple of the component of $T^2 w_0$, hence zero. To
obtain a uniform bound, if the quadratic source vanishes, assign weights
$\(3 comma 2 comma 1\)$ to the three coordinates in ascending order. If the
$2 arrow.r 1$ coefficient vanishes, weights $\(3 comma 2 comma 2\)$ suffice; if
the $1 arrow.r 0$ coefficient vanishes, weights $\(3 comma 3 comma 2\)$ suffice.
All affine and weak-triangular terms respect the weights, as do the
remaining strict bilinear dependencies. Induction bounds every iterated
coordinate by its weight, hence by three.

For sharpness, over $bb(Q)$ take basis $e comma u comma w_1 comma w_2 comma w_3$ with $e$ of
weight one and the other vectors of weight zero; the only nonzero
products, up to commutativity, are
$ e^2 = e + u comma #h(1em) e u = u\/2 comma #h(1em) u^2 = w_1 comma #h(1em) u w_1 = w_2\/2 comma #h(1em) e w_1 = w_3 . $
Generation follows directly in that order from $e$. The weight-zero
ideal and square-zero subspace satisfy the displayed hypotheses. This
table obeys the homogeneous identity
$x^5 - 3 / 2 omega\(x\)x^4 + 1 / 2 omega\(x\)^2 x^3 = 0$. At
$x = e + u$, the weight, $u comma w_1 comma w_3$ coordinates of any hypothetical
monic degree-four relation are inconsistent. Indeed, writing its
coefficients as $c_0 comma c_1 comma c_2$ multiplying the first, second and third
normalized powers, respectively, the four coordinate residuals
$h_e comma h_u comma h_(w_1) comma h_(w_3)$ obey
$4 h_u - 4 h_e - 4 h_(w_1) + 2 h_(w_3) = 1$. No relation of degree at
most four exists, by padding. The squaring map in coordinates
$\(u comma v_2 comma v_1 comma v_0\)$ corresponding to $\(u comma w_1 comma w_2 comma w_3\)$ is
$ \(u + 1 comma med u^2 comma med u v_2 comma med 2 v_2\). $ The second iterate has
$v_1 = u^3 + u^2$, of degree three. Thus the exact rank-five, monogenic
rational witness attains degree three; it also extends by its literal
rational multiplication table to the algebraic closure of $bb(Q)$.~◻

]
The native upper theorem is
`RankFiveSharpThreeBound.``monogenic_dim_three_degree` on the actual
split table, algebraically closed field, rank at most five and
$dim W = 3$. The independent native rational witness checks actual
generation, exact rank, the square-zero geometry, the literal polynomial
iterates and degree-three equality. The proof does not assert a
degree-three bound in higher-dimensional $W$ or for arbitrary
codimension.

= A dimension-free plenary bound for the hyperplane case
<a-dimension-free-plenary-bound-for-the-hyperplane-case>
We return to the original hyperplane hypothesis on the stable
square-zero ideal. In contrast to the small-ideal bounds proved above,
the following estimate has no restriction on the dimension of the ideal.

#block[
*Theorem.* Let $K$ be any field of characteristic different from two and three, and
let $V$ be a finite-dimensional commutative baric nonassociative algebra
generated by a weight-one element $e$, of principal train rank at most
five. Suppose a subspace $W$ of the weight-zero ideal $N_0$ is a
hyperplane of $N_0$, is stable under multiplication by $e$, satisfies
$W^2 = 0$, and contains $N_0^2$. For any complement vector
$n in N_0 without W$, there is a fixed basis $\(w_i\)$ of $W$ and, for
each $k gt.eq 0$, polynomials $f_k,g_(k i)$ over $K$ in the coordinates
$\(u,z\)$ of total degree at most seven, such that the literal $k$-fold
repeated squaring of $e + u n + sum_i z_i w_i$ equals
$ e + f_k\(u,z\)n + sum_i g_(k i)\(u,z\)w_i . $ Thus the weight-one
plenary polynomial degrees are uniformly bounded by seven, independently
of the dimension.

]
#heading(level: 2, numbering: none)[A square relation for the quadratic
spectral polynomial]
<a-square-relation-for-the-quadratic-spectral-polynomial>
First work over an algebraically closed field. Use the hyperplane
coordinates of the first part of the paper, writing
$ e^2 = e + a n + d_0,quad e n = epsilon n + v,quad e w = B w,\
n^2 = w_0,quad n w = A w,quad W^2 = 0 . $
Generation forces $a eq.not 0$. Replace $n$ by $a n + d_0 = e^2 - e$,
obtaining a new coordinate table with $a = 1,d_0 = 0$. This linear
change fixes $e$ and $W$; the operators on $W$ become $a A,B$. It
preserves both the original generation and the rank identity. Vanishing
of any operator word with a specified number of $A$'s in the normalized
table implies its vanishing in the old table, by division by the
corresponding power of $a$.

We use the train-derived identities established in the hyperplane
argument: $A^4 = 0$, and, for a monic quadratic $P\(T\)= T^2 + p T + q$,
the affine identity
$ P\(B + t A\)#scale(x: 120%, y: 120%)[$\($]\[1 +\(2 epsilon - 1\)t\]A +\(B + t A - epsilon I\)\(2 B + 2 t A - I\)#scale(x: 120%, y: 120%)[$\)$] = 0 #h(2em)\(t in K\). #h(1em) "(D1)" $
Here the quadratic arises after the cubic train polynomial is factored
by $T - epsilon$. Write $P_0 = P\(B\)$,
$C =\(B - epsilon I\)\(2 B - I\)$, and $M = B A + A B + p A$. At
$t = 0$, (D1) gives $ P_0 A = - C P_0,#h(2em) P_0 B = B P_0 . #h(1em) "(D2)" $ Hence
both $ker P_0$ and $ker P_0^2$ are invariant under $A,B$.

For completeness the constant and linear coefficients of the train tail
provide the extra information that uses generation, rather than just a
flag. The normalized tail of the cubic relation at zero $W$-coordinate
has the form
$ v + t\(2 B v - v + w_0\)+ t^2\(B w_0 +\(epsilon - 1\)w_0 + 2 A v\)+ t^3 A w_0 . $
Applying $P\(B + t A\)$ gives zero. Comparison of the constant and
linear coefficients yields
$ P_0 v = 0,#h(2em) P_0\(2 B v - v + w_0\)+ M v = 0 . $ Since
$v in ker P_0$, invariance gives $M v in ker P_0$ as well. Applying
$P_0$ to the second equality shows $P_0^2 w_0 = 0$. The subspace
$S = ker P_0^2$ of $W$ is invariant under $A,B$ and contains $v,w_0$.
Then $K e + K n + S$ is a subalgebra containing $e$, by the normalized
multiplication table. Monogenicity forces $S = W$. In particular
$ P_0^2 = 0 . #h(1em) "(D3)" $

#heading(level: 2, numbering: none)[Two letters enter the quadratic
kernel]
<two-letters-enter-the-quadratic-kernel>
Equation (D2) and $A^4 = 0$ imply $C^4 P_0 = 0$. On the image of $P_0$,
equation (D3) says that $P\(B\)= 0$. If the two roots of $P$ are
distinct, the spectral projections split this image into the two
eigenspaces for $B$. On each of these $C$ acts by a scalar, so $C^4 = 0$
implies $C = 0$. If the root is repeated, say $b$, then $B = b I + J$ on
the image, with $J^2 = 0$. Thus
$C =\(b - epsilon\)\(2 b - 1\)I +\(4 b - 2 epsilon - 1\)J$. If the
scalar part is nonzero this operator is invertible; otherwise its square
is zero. In either case the identity $C^4 = 0$ implies $C^2 = 0$ on the
image. We have proved $C^2 P_0 = 0$. It follows from (D2), since $C$
commutes with $B$, that the image of any word in $A,B$ containing at
least two letters $A$ lies in $ker P_0$.

#heading(level: 2, numbering: none)[Four letters annihilate the
quadratic kernel]
<four-letters-annihilate-the-quadratic-kernel>
Set $L = ker P_0$, and restrict both operators to this invariant space.
Thus $P\(B\)= 0$ on $L$. We claim that every word containing at least
four $A$'s is zero on $L$.

For distinct roots $r,s$, let $E,F$ be the respective spectral
projections. Put $X = E A E$, $Y = F A F$, $U = E A F$, $T = F A E$. The
linear coefficient of (D1) on $L$ is $M\(A + C\)= 0$. Since
$p = -\(r + s\)$, we have $M =\(r - s\)X +\(s - r\)Y$. Projecting onto
its two output blocks gives
$ X A = - c_r X,quad Y A = - c_s Y,#h(2em) c_j =\(j - epsilon\)\(2 j - 1\). $
In particular $X U = Y T = 0$ and $X A = X^2$, $Y A = Y^2$. As
$A^4 = 0$, $X^5 = X A^4 = 0$ and likewise $Y^5 = 0$. Combined with
$X^2 = - c_r X$, $Y^2 = - c_s Y$, this gives $X^2 = Y^2 = 0$, whether or
not the respective scalar is zero. Therefore
$ A E A = T A,quad A F A = U A,quad U^2 = T^2 = 0 . $ A term
$A E_i A E_j A E_k A$, with each projector in ${ E,F }$, is the product
of the corresponding three letters $T,U$ followed by $A$. Adjacent
equal letters kill the term. The two alternating terms sum to $A^4 = 0$
by $E + F = I$. Left multiplication by $E$ separates them, since
$E T = 0$ and $E U = U$, so each term is zero. As every power of $B$ is
a linear combination of the two projectors, the claimed four-letter
vanishing follows.

For a repeated root $b$, put $J = B - b I$ and $R = J A + A J$. We have
$J^2 = 0$ and $A^4 = 0$. Set
$ Delta =\(b - epsilon\)\(2 b - 1\),quad s = 4 b - 2 epsilon - 1,quad d = 4 b - 2 . $
The coefficients of degrees one, two and three in (D1) restricted to $L$
give, respectively, $ R\(A + Delta I + s J\) & = 0,\
R\(2 R + d A\)+ A^2\(A + Delta I + s J\) & = 0,\
2 R A^2 + A^2\(2 R + d A\) & = 0 . #h(1em) "(D4)" $ If $Delta eq.not 0$, the earlier
common invariant flag for $A,B$ gives a simultaneous triangular basis
on $L$. Both $A$ and $J$ are nilpotent, hence strictly triangular in
that basis. The first equation gives $R = 0$, as $A + Delta I + s J$ is
invertible. Now $J A = - A J$ and $A^4 = 0$ imply the claim.

If $Delta = 0$, equation (D4) may be rewritten as
$ R A = - s R J,\
A^3 + s A^2 J - s d R J + 2 R^2 = 0,\
2 A^2 R - 2 s R^2 + d A^3 = 0 . #h(1em) "(D5)" $
Here $J A = R - A J$ and $J R = R J$. These give $R A J = 0$,
$R J A = R^2$, and $R A^2 = - s R^2$. Right multiplication of the middle
equality in (D5) by $J$ gives $A^3 J = - 2 R^2 J$. Left multiplication
by $J$, substituting
$ J A^2 = R A - A R + A^2 J,quad J A^3 = R A^2 - A R A + A^2 R - A^3 J, $
and the last equality in (D5), gives $- d A^3\/2 + 4 R^2 J = 0$. Right
multiplying again by $J$ gives $d R^2 J = 0$. If $d = 0$, the former
equation directly gives $R^2 J = 0$; otherwise the latter does. Thus
$A^3 J = 0$ and $A^2 R J = 0$. Also the last relation in (D5) gives
$A^3 R = s A R^2$. If $d = 0$, multiply the middle relation by $A$ on
the left to get $2 A R^2 = 0$. If $d eq.not 0$, then $A^3 = 0$, and
$s = 2 b - 1 eq.not 0$ because $Delta = 0$ forces $b = epsilon$ in this
case. Again $A R^2 = 0$. We have established
$ A R^2 = A^3 R = A^2 R J = A^3 J = R^2 J = 0 . #h(1em) "(D6)" $ Equations (D5)--(D6),
together with $J A = R - A J$, kill every length-five word in the
letters $A,J$. In detail, words with $J J$ or $A A A A$ vanish
immediately; the remaining patterns
$ A J A A A,med A A J A A,med J A J A A,med A A A J A,med J A A J A,\
A J A J A,med J A A A J,med A J A A J,med A A J A J,med J A J A J $
are respectively reduced by moving $J$ to the right using
$J A = R - A J$, $J R = R J$, $R A = - s R J$, and (D6). For example,
$J A^2 J = - A R J$ and $A R J A = A R^2 - A R A J = 0$, which kill
$J A A J A$ and $A J A J A$; $J A J A J = R^2 J = 0$. The full set of
ten reductions is the native ring lemma `fiveWords_from_reduced`, with
(D6) verified by `reduced_from_coefficients`. Any word of length at
least five has a zero length-five factor. Words containing four $A$'s of
length four are $A^4$. Replacing powers of $B$ by polynomials in $J$
therefore completes the repeated-root proof.

Combining the two-letter entry into $L$ with the four-letter vanishing
there proves that every word containing at least six letters $A$
annihilates $W$. This annihilation also holds in the original,
unnormalized coordinates.

#heading(level: 2, numbering: none)[Literal polynomial degrees and
arbitrary ground field]
<literal-polynomial-degrees-and-arbitrary-ground-field>
In the original table, write the $k$-th square iterate as
$e + u_k n + z_k$, where $z_k in W$. The actual bilinear multiplication
gives the polynomial recursion $ u_(k + 1) & = a + 2 epsilon u_k,\
z_(k + 1) & = d_0 + 2 u_k v + u_k^2 w_0 + 2 B z_k + 2 u_k A z_k . $ The
scalar coordinate has degree at most one. Expand the second recursion
into a sum of vectors obtained by operator words in $A,B$ applied to
basis vectors or to the three source vectors $d_0,v,w_0$. Each source
coefficient has degree at most two (initial coordinates at most one). A
left multiplication by $B$ does not increase this degree, and a left
multiplication by $A$ increases it by at most one. All words containing
six $A$'s vanish. The surviving terms have at most five such letters,
and hence total degree at most $2 + 5 = 7$. This argument counts literal
polynomial degrees, not only values of polynomial functions.

For a general field $K$, use the actual splitting
$V = K e xor K n xor W$. Extend the chosen basis and table coefficients
injectively to the algebraic closure. The rank-at-most-five polynomial
relation is homogeneous of degree at most five after its weight factors
are restored. As proved in the earlier field-extension section, it is a
polynomial identity also when $K$ is finite: a homogeneous polynomial of
degree at most the field cardinality cannot vanish on every vector
without being zero. In characteristic different from two and three a
finite field has at least five elements. Thus its coefficient identity
survives scalar extension. The algebra generated by the extended $e$
contains the scalar-extended span of the original generated algebra, so
it is the entire extension.

The preceding annihilation applies to the lifted operators. Matrix entry
extension in a fixed basis commutes with composition, and it is
injective. Each six-$A$ word therefore already vanishes over $K$. The
original recursion over $K$ gives the same degree bound; no descent of a
triangular basis is required. Transporting back along the actual split
linear equivalence proves the displayed identity for every weight-one
vector of the original ambient algebra.

#heading(level: 2, numbering: none)[Native statement]
<native-statement>
The split-coordinate result is `RankFiveQ1OriginalDegree.`
`original_degree_seven`. Its core uses the exact word annihilation
theorems `spectral_square`, `two_A_image`, `kernel_four_words`, and
`original_six_words`. The native theorem `RankFiveQ1AnyFieldDegree.`
`ambient_degree_seven_any_field` has the actual original multiplication,
weight map, generator and hyperplane ideal data, without a preassigned
split table or infinitude assumption. It constructs one fixed basis,
sequences of genuine multivariate polynomials of total degree at most
seven, and exact equality of their evaluations with the ambient repeated
squares. The field-extension proof includes an actual nonzero-ideal
example over the field with five elements. These results do not assert
that seven is optimal, nor that the unrestricted plenary-degree question
for signed train algebras is settled.

#heading(level: 2, numbering: none)[A genuine degree-four example]
<a-genuine-degree-four-example>
For a lower bound on the optimal degree, the following example shows that the
dimension-three conclusion cannot be extended unchanged to all
hyperplane dimensions.

Over $bb(Q)$, take the basis $e,n,v,w,a,p,q,z$, with weight one
on $e$ and zero on the other basis vectors. Set
$ e^2 = e + n,quad e n = 1 / 2 n + v,quad n^2 = w, $ and let
$W = ⟨ v,w,a,p,q,z ⟩$, with $W^2 = 0$. The two
actions on $W$ are $B = I\/2 + J$, $A$, where
$ J v = p,quad J w = q,quad J q = a,#h(2em) A w = a,quad A p = - a,quad A a = z . $
All unspecified actions of $J,A$ vanish. The whole table is extended
bilinearly and commutatively. The weight-zero ideal is $bb(Q) n xor W$.
The required geometry is immediate from this table. It is monogenic,
since starting at $e$ we recover
$ n = e^2 - e,quad v = e n - n\/2,quad w = n^2,quad a = n w,\
p = e v - v\/2,quad q = e w - w\/2,quad z = n a . $ The actions do not
commute, as $\(A B - B A\)v = - a$.

The table satisfies the homogeneous principal train identity
$ x^5 - 5 / 2 omega\(x\)x^4 + 9 / 4 omega\(x\)^2 x^3 - 7 / 8 omega\(x\)^3 x^2 + 1 / 8 omega\(x\)^4 x = 0 . $
Equivalently its weight-one polynomial is $T\(T - 1\)\(T - 1\/2\)^3$.
This identity is verified by substituting the displayed bilinear table
in the recursive principal powers and expanding the eight coordinate
residuals; the native `RankFiveSharpFourRank1` through
`RankFiveSharpFourRank4` modules check all eight polynomial identities
by exact ring algebra. No degree-four monic train identity can hold: at
$x = e$ the $p$-coordinate of $e^4$ is one whereas its coordinates in
$e,e^2,e^3$ are zero. A smaller identity would pad to degree four.
Thus the rank is exactly five.

On the weight-one hyperplane write the coordinates after the initial $e$
as $\(u,V,W_1,A_1,P_1,Q_1,Z\)$, in the displayed basis order.
Literal squaring sends these coordinates to
$ u' & = u + 1, & V' & = V + 2 u, & W'_1 & = W_1 + u^2,\
P'_1 & = P_1 + 2 V, & Q'_1 & = Q_1 + 2 W_1,\
A'_1 & = A_1 + 2 Q_1 + 2 u\(W_1 - P_1\), & Z' & = Z + 2 u A_1 . $ The
degree caps $1,1,2,3,1,2,4$ in the order
$\(u,V,W_1,A_1,P_1,Q_1,Z\)$ are preserved by this recursion; all
initial coordinates have degree one. The first, second and third square
iterates are actual polynomial substitutions, not principal powers. At
the third square the $Z$-coordinate is
$ 4 u^4 + R\(u,V,W_1,A_1,P_1,Q_1,Z\), $ with $deg R lt.eq 3$. For
example, the pure term follows by setting all six initial ideal
coordinates to zero: after the first square $W_1 = u^2$ and
$A_1 = Z = 0$  after the second square $A_1 = 2\(u + 1\)u^2$, $Z = 0$ 
after the third square the pure term is $4\(u + 2\)\(u + 1\)u^2$. The
degree caps show that the terms containing an initial ideal coordinate
have degree at most three: their contributions to $V,W_1,P_1,Q_1$
remain linear in those coordinates, their contributions to $A_1$ have
degree at most two, and their contributions to $Z$ at most three. This
gives the stated nonzero quartic coefficient.

Since $bb(Q)$ is infinite, polynomial functions on this affine space
have unique polynomial representatives: a polynomial agreeing everywhere
with the third $Z$-coordinate must coincide with the displayed
polynomial. In particular no polynomial of degree at most three
represents this coordinate. Changing linear basis cannot make every
output coordinate cubic, since an old coordinate is a fixed linear
combination of new coordinates after a linear substitution of inputs.

The exact native statements `exact_rank_five`, `witness_dimensions`,
`witness_global_degree`, and `literal_degree_four` verify these claims.
The final theorems `RankFiveSharpFourOriginalLower.`
`literal_minimum_degree` and `no_cubic_literal` establish the lower
bound for any polynomial representing the same actual output, rather
than just the chosen formula. A negative control removes the signed
product $n p = - a$, and the exact rank-identity residual then fails at
$e + n$. Together with the general theorem this proves that the optimal
universal hyperplane-case degree bound is at least four. No minimality of this example's dimension is asserted. The next sections attain this lower bound uniformly.

= Degree four for a split distinct-root quadratic tail
<degree-four-for-a-split-distinct-root-quadratic-tail>
The general bound can be lowered to four when the quadratic tail has
distinct roots in the coefficient field. This is a statement about a
specified split table and a chosen cubic relation; it does not assert
that every allowable relation has this root pattern.

#block[
*Theorem (distinct roots).* Let $K$ be an infinite field of characteristic different from two, and
let the split hyperplane table, generator, and principal rank at most
five satisfy the hypotheses used above. Suppose the chosen actual cubic
relation for its train tail has coefficients $q_2,q_1,q_0$ and the
associated quadratic splits as
$ P\(T\)= T^2 +\(q_2 + epsilon\)T + q_1 + epsilon\(q_2 + epsilon\)=\(T - r\)\(T - s\),#h(2em) r eq.not s in K . $
Then the literal repeated-square polynomial coordinates in a fixed basis
have total degree at most four at every iterate.

]
#block[
#emph[Proof.] Use the normalized table $a = 1,d_0 = 0$ as before,
abbreviating $P_0 = P\(B\)$, $L = ker P_0$, and
$C =\(B - epsilon I\)\(2 B - I\)$. From the preceding section
$P_0^2 = 0$, $A^4 = 0$, and $P_0 A = - C P_0$. In the distinct-root case
the proof of the two-letter kernel entry actually gave $C P_0 = 0$.
Hence $A\(W\)subset.eq L$.

The generalized spectral projections $E,F$ onto
$ker\(B - r I\)^2,ker\(B - s I\)^2$ satisfy $E + F = I,E F = F E = 0$.
Write $B = r E + s F + J$ with $J^2 = 0$, $J$ commuting with the
projections and $ker J = L$. In particular $J A = 0$. Put
$ X = E A E,quad Y = F A F,quad U = E A F,quad V = F A E,#h(2em) M = B A + A B -\(r + s\)A . $
As operators on the whole space, $M =\(r - s\)\(X - Y\)+ A J$. On $L$
the earlier restricted alternating identities give $X A = Y A = 0$,
$A E A = V A$, $A F A = U A$. On the whole space this implies
$X A^2 = Y A^2 = 0$, since $A\(W\)subset.eq L$  thus $M A^2 = 0$. The
degree-three coefficient of the affine identity, divided by two, is
$ M A^2 + A^2 M +\(r + s - 1\)A^3 = 0 . $ Consequently
$A^2 M = -\(r + s - 1\)A^3$ and $A^3 M = 0$. Expanding $A^3 M = 0$ using
the formula for $M$ and $A^4 = 0$ gives $A^3 X = A^3 Y$. Right
multiplication by $E$ shows that both sides vanish. Since
$A = X + Y + U + V$, we then have $A^3 U + A^3 V = 0$, and right
multiplication by $E$ again separates the two terms. Thus
$ A^3 E A = A^3 F A = 0 . #h(1em) "(S1)" $

On $L$, every word $A E_i A E_j A$ is a product of two letters chosen
from $U,V$ followed by $A$. The same letters square to zero, and the
two alternating products have opposite projection ranges. Hence if
$A^3 x = 0$ for $x in L$, each projected path is zero on $x$. Apply this
to $E_k A x$ for arbitrary $x in W$, using (S1). Every projected
four-letter path on $W$ vanishes, so expanding each power of $B$ between
the $A$'s in the two spectral projections gives vanishing of every word
with at least four occurrences of $A$.

It remains to improve the count for the quadratic source $w_0$, because
its initial polynomial degree is two. The actual coefficients zero, one,
three and five of the normalized train tail give
$ P_0 v = 0,quad P_0 w_0 + M v = 0,quad A^3 w_0 = 0,\
P_0 A w_0 + M\(B w_0 +\(epsilon - 1\)w_0 + 2 A v\)+ A^2\(2 B v - v + w_0\)= 0 . #h(1em) "(S2)" $
Since $P_0 =\(r - s\)\(E - F\)J$, the first two equations imply
$ E J w_0 = - E A E v,#h(2em) F J w_0 = - F A F v . #h(1em) "(S3)" $ Each of these
nil-part source terms contains one extra $A$  accordingly all ensuing
three-letter projected paths on them vanish by the four-letter result.

For the two remaining projected source terms, we first show
$A^2 E_i A E_j w_0 = 0$ for each $i,j in { E,F }$. Write
$c = r + s - 1$. From (S3), (S1) implies
$A^3 J E w_0 = A^3 J F w_0 = 0$. The identity $A^2 M = - c A^3$,
evaluated on $E w_0,F w_0$, therefore gives the two diagonal equalities
$ \(r - s\)A^2 E A E w_0 = - c A^3 E w_0,#h(2em) -\(r - s\)A^2 F A F w_0 = - c A^3 F w_0 . $
If $c eq.not 0$, apply $A^2$ to the final relation in (S2) and use
$A^4 = 0$, $P_0 A = 0$ and $A^3 w_0 = 0$  this gives $A^3 B w_0 = 0$.
Because $B = r E + s F + J$ and $A^3 J w_0 = 0$, the two relations
$A^3 E w_0 + A^3 F w_0 = 0$ and $r A^3 E w_0 + s A^3 F w_0 = 0$ imply
that each summand vanishes. It follows that both diagonal and both
off-diagonal paths are zero.

If $c = 0$, the same displayed diagonal equalities already give zero,
and $A^3 w_0 = 0$ implies that the two off-diagonal paths sum to zero.
At least one of $\(r - epsilon\)\(2 r - 1\)$,
$\(s - epsilon\)\(2 s - 1\)$ is nonzero: $r + s = 1$ and distinctness
exclude either root being $1\/2$, and at most one root equals $epsilon$.
On $L$, suppose the first scalar $c_r$ is nonzero, the other case being
symmetric. The first affine coefficient $M\(A + C\)= 0$ and $M A = 0$ on
$L$ give $X = 0$ there by evaluating on the $r$-eigenspace. Also
$M^2 = 0$ on $L$ from the restricted diagonal squares. As $r + s = 1$,
the second affine coefficient becomes $2 M^2 + A^2\(A + C\)= 0$, giving
$A^3 E + c_r A^2 E = 0$. The identities $X = 0$ and $Y A = 0$ imply that
$A^2 E$ takes values in the $r$-eigenspace and $A^3 E$ in the
complementary eigenspace. Project onto the former to obtain $A^2 E = 0$
on $L$. In particular $A^2 E A F w_0 = 0$, and the other off-diagonal
path vanishes by their sum. This covers the exceptional case as well.

For each $x = E_i A E_j w_0 in L$, we have just shown $A^2 x = 0$ by the
four branch identities. The two-term identity $A^2 = V A + U A$ on $L$
separates its opposite projection ranges. Thus every path
$A E_i A E_j A E_k w_0$ vanishes individually. Finally every power of
$B$ expands into a linear combination of $E,F,E J,F J$, since
$J^2 = 0$. The projected source paths and (S3) then show that every word
with at least three letters $A$ annihilates $w_0$. This uses the actual
coefficient constraints, including the exceptional root sum one, rather
than assuming that a Jordan basis is sufficient for the stronger degree
bound.

Transport the four-letter operator annihilation through the
normalization by scaling the $A$-letters. For the source annihilation,
the normalized seed is $a^2 w_0 + 2 a A d_0$. Three-letter words
annihilate this combination, and their application to $A d_0$ vanishes
by the already transported four-letter result. Since $a eq.not 0$, the
original $w_0$ is also annihilated by the three-letter words. In the
literal polynomial recurrence, terms from $d_0,v$ and initial basis
coordinates start at degree at most one, and surviving terms have at
most three $A$-letters. Terms from $w_0$ start at degree at most two and
have at most two such letters. Both bounds give degree at most four.~◻

]
The native theorem `RankFiveQ1DistinctDegree.`
`original_distinct_degree_four` has the explicit split table, actual
generation and principal rank assumptions, an infinite field with two
nonzero, and the actual chosen cubic relation with two distinct split
quadratic roots. It constructs fixed-basis polynomial coordinates and
their exact literal square evaluations. Its intermediary
`original_distinct_words` proves both word-annihilation bounds. A
genuine monogenic rational three-dimensional model checks the
exceptional root sum one and the ordinary root sum two using valid
chosen cubic tails; a changed constant coefficient fails the actual
vector identity at the weight-one generator. These controls do not
assert that the quadratic tail is unique, or that the universal
hyperplane bound is four when roots coalesce.

= The repeated quadratic root and the sharp uniform degree
<the-repeated-quadratic-root-and-the-sharp-uniform-degree>
We now remove the split distinct-root hypothesis of the preceding
refinement. The original-ground-field assertion is as follows.

#block[
*Theorem (sharp degree four).* Let a finite-dimensional commutative baric algebra over
a field $K$ of characteristic different from two and three satisfy the
geometric hyperplane hypotheses of the first theorem: a weight-one
monogenic generator $e$, principal train rank at most five, and a
subspace $W subset.eq ker omega$ of codimension one in $ker omega$ with
$W^2 = 0$, $e W subset.eq W$, and $\(ker omega\)^2 subset.eq W$. For the
chosen lift $n$ of a basis vector of $ker omega\/W$, there is a single
basis $\(w_i\)$ of $W$ and, for every $k gt.eq 0$, polynomials
$f_k,g_(k,i)$ over $K$ of total degree at most four such that the
actual $k$-fold repeated square of $e + u n + sum_i z_i w_i$ is
$ e + f_k\(u,bold(upright(z))\)n + sum_i g_(k,i)\(u,bold(upright(z))\)w_i . $
The bound four is sharp for this class of literal weight-one iteration
maps, already over $bb(Q)$.

]
As before we may begin over the algebraic closure and use the actual
normalized table $e^2 = e + n$, with the linear actions $A\(w\)= n w$
and $B\(w\)= e w$. The associated cubic train tail has a monic quadratic
factor $P$  choose its roots in the algebraic closure. The preceding
distinct-root proof gives the following two identities when its roots
differ:


- Every word in $A,B$ containing at least four $A$ is the zero operator.
- Every word in $A,B$ containing at least three $A$ annihilates $w_0=n^2$. (U1)

To complete the upper bound it suffices to establish both for a repeated
root.

#heading(level: 2, numbering: none)[The nonzero-cross branch]
<the-nonzero-cross-branch>
Let $P\(T\)=\(T - b\)^2$, put $J = B - b I$, $R = J A + A J$, and write
$ Delta =\(b - epsilon\)\(2 b - 1\),quad s = 4 b - 2 epsilon - 1,quad d = 4 b - 2 . $
The earlier quadratic spectral-square identity gives $P\(B\)^2 = 0$, and
$P\(B\)A = - C P\(B\)$ with $C =\(B - epsilon I\)\(2 B - I\)$. Using
$A^4 = 0$ yields $C^4 P\(B\)= 0$. When $Delta eq.not 0$, the action of
$C$ is invertible on $ker\(B - b I\)^2$: there it is $Delta I$ plus a
nilpotent operator. Since the image of $P\(B\)$ is contained in that
kernel, we obtain $P\(B\)= J^2 = 0$ throughout $W$. The common invariant
flag from the geneticity proof makes both $A$ and $J$ strictly
triangular. The operator $A + Delta I + s J$ is therefore invertible.
The first two coefficient identities (D4) imply
$ R\(A + Delta I + s J\)= 0,#h(2em) R\(2 R + d A\)+ A^2\(A + Delta I + s J\)= 0 . $
Thus $R = 0$, then $A^2 = 0$. As $J A = - A J$, every word having two or
more occurrences of $A$ vanishes, which is stronger than (U1).

#heading(level: 2, numbering: none)[Zero-cross branch: seven-letter
truncation]
<zero-cross-branch-seven-letter-truncation>
Suppose now $Delta = 0$. Let $L = ker P\(B\)$. It is an invariant
subspace for $A,B,J$. On the full space,
$ P\(B\)A = - s J P\(B\),#h(2em) P\(B\)J = J P\(B\),#h(2em) J^2 P\(B\)= 0 . $
Hence any two letters in $A,J$, in either order, send $W$ into $L$. The
restricted repeated-root calculation (D5)--(D6) established that every
word of length five in $A,J$ annihilates $L$. Consequently every word
of length at least seven in the full space vanishes: apply its rightmost
two letters first, then the remaining five or more. This is an actual
operator identity; it is not a cutoff assumed for a finite search.

#heading(level: 2, numbering: none)[Full coefficient relations and
source rows]
<full-coefficient-relations-and-source-rows>
On the original full space (not merely $L$), put
$L_0 = A + s J + 2 J^2$, $L_1 = 2 R + d A$. The affine pencil identity
(D1) expands as
$ \(J^2 + t R + t^2 A^2\)\(L_0 + t L_1 + 2 t^2 A^2\)= 0 . $ Together
with $A^4 = 0$ and $P\(B\)^2 = 0$, its coefficients give the six
operator equations $ r_0 = J^4 = 0, & r_1 = A^4 = 0,\
r_2 = J^2 L_0 = 0, & r_3 = J^2 L_1 + R L_0 = 0,\
r_4 = 2 J^2 A^2 + R L_1 + A^2 L_0 = 0, & r_5 = 2 R A^2 + A^2 L_1 = 0 . #h(1em) "(U2)" $
Write $v$ for the defect of $e n$ in the normalized table and $w = w_0$.
With $kappa = 2 b - 1$, $lambda = b + epsilon - 1$, let
$ y_0 & = v,#h(2em) y_1 = kappa v + 2 J v + w,\
y_2 & = 2 A v + lambda w + J w,#h(2em) y_3 = A w . $ The actual cubic
train tail gives the vector identity
$ \(J^2 + t R + t^2 A^2\)sum_(i = 0)^3 t^i y_i = 0 . $ Its coefficients
are
$ h_i = J^2 y_i + R y_(i - 1) + A^2 y_(i - 2) = 0 quad\(0 lt.eq i lt.eq 5\), #h(1em) "(U3)" $
with $y_j = 0$ outside $0 lt.eq j lt.eq 3$. These are source identities,
not arbitrary additional assumptions on the vectors.

#heading(level: 2, numbering: none)[Three scalar normal forms]
<three-scalar-normal-forms>
If $s = 0$, the equation $Delta = 0$ implies $b = epsilon = 1\/2$. Thus
$\(s,d,kappa,lambda\)=\(0,0,0,0\)$. If $s eq.not 0$, set
$a = s^(- 2) A$, $j = s^(- 1) J$, and $z = s^(- 1) w$. Equations (U2)
are homogeneous for this weighted scaling and become the same equations
with $s = 1$ and $d$ replaced by $d\/s$. In (U3) divide the $i$-th row
by $s^(i + 2)$, leaving $kappa\/s,lambda\/s$ and the seeds $v,z$.
There are exactly two possibilities:


#align(center)[#table(columns: 4, inset: (x: 5pt,y: 3pt), align: center, stroke: none,
[Case], [$d/s$], [$kappa/s$], [$lambda/s$],
[$2b=1$], [0], [0], [−1/2],
[$2b eq.not 1, b=epsilon$], [2], [1], [1])]

For the scaled cases we
double the vector rows, so their coefficients are integers; this is
legitimate because two is invertible. Thus the full problem reduces to
three exact finite relation systems. Word-length vanishing is preserved
by scaling, and replacing $B = b I + J$ by its expansion preserves the
number of occurrences of $A$.

#heading(level: 2, numbering: none)[Exact word certificates]
<exact-word-certificates>
It remains to check words of length at most six in each of the three
normal forms. The operator targets contain at least four $A$'s (three in
the last, stronger case), and the vector targets contain at least three
$A$'s on $w$ (two in the last case). For this paragraph we use $A,J,w$
also for their rescaled counterparts. Reduce words modulo the
length-at-least-seven identity, not modulo commutativity. A certificate
for an operator target $T$ is an identity
$ 2^e T = sum_nu c_nu U_nu r_(i_nu) V_nu, #h(1em) "(U4)" $ modulo words of length at
least seven, with integer coefficients $c_nu$, words $U_nu,V_nu$ and
$e in { 0,1,2 }$. For a source target $T w$, the corresponding right
side consists of the same operator rows applied to either $v$ or $w$,
together with left-word multiples of the source rows (U3) (doubled in
the two scaled cases). This gives an elementary linear identity in the
noncommuting word symbols. Every term on its right is zero, and the
nonzero powers of two are invertible over the field.

For example, in the unscaled $s = 0$ case the operator certificate for
$A A J A J A$ is
$ A^2 J r_3 - A^2 r_2 A = A^2 J A J A, $ modulo words of length at least seven,
obtained by expanding $R = J A + A J$ in (U2). A source certificate is
$ \(A^2 r_2 - 2 A^2 r_0\)w = A^2 J^2 A w . $ These illustrate why the
full coefficient identities and the long-word cutoff, rather than
commuting polynomial identities, are necessary.

The full exact certificate inventory is:


#align(center)[#table(columns: 5, inset: (x: 5pt,y: 3pt), align: center, stroke: none,
[Normal form], [Operator targets], [Terms], [Source targets], [Terms],
[$s=0$], [10], [32], [20], [159],
[$s eq.not 0, d/s=0$], [10], [199], [20], [791],
[$s eq.not 0, d/s=2$], [10], [490], [15], [1168],
[Total], [30], [721], [55], [2118])]

There are 85 target identities
and 2839 sparse contextual relation terms. The accepted Lean source
supplies the integer identities directly; every contextual row is proved
using (U2), (U3), linearity and the already established long-word
vanishing, and the combination is checked by the native module
normalization tactic. There is no assumption that a numerical row-space
test is valid in the coefficient field. The six coverage lemmas consider
all $1 + 2 + dots.h.c + 64 = 127$ binary words of length at most six for
their respective target predicate, discarding inadmissible counts and
using a certified zero factor for the nonminimal patterns. For source
targets the zero source word is a suffix, or an already-zero operator
factor occurs. The final three normal-form results therefore cover every
relevant word, including arbitrary length by the proven truncation. The
coefficients and exact expanded identities, with their coverage lemmas,
are provided in the formal source.

This proves (U1) for the normalized repeated-root table. Returning to
the original table scales $A$ by a nonzero scalar and replaces the
normalized seed by $a_0^2 w_0 + 2 a_0 A d_0$, where $a_0 eq.not 0$ was
the coefficient of $n$ in $e^2 - e$. The extra term is annihilated by
every word with three $A$'s, by the four-letter operator identity.
Dividing by the nonzero scalars gives exactly (U1) for the original
seed.

#heading(level: 2, numbering: none)[Polynomial degree and descent]
<polynomial-degree-and-descent>
The previous recurrence expresses the current weight-zero coordinate as
a sum of operator words multiplied by scalar polynomials. The initial
vector, $d_0$ and $v$ have initial scalar degree at most one; the
quadratic source $w_0$ has initial scalar degree at most two. Each
$A$-letter adds at most one degree, and a $B$-letter does not add
degree. By (U1) at most three $A$'s survive on a degree-one source and
at most two on $w_0$. The quotient coordinate is affine, so all literal
output coordinates have degree at most four.

The earlier scalar-extension theorem lifts the actual homogeneous
principal identity and monogenicity to the algebraic closure, including
the original finite-field cases of characteristic different from two and
three. Over that closure the quadratic has either distinct or repeated
roots. The word identities just proved descend by injectivity of the
lifted linear maps; this includes the annihilator of the actual
quadratic seed. Thus the word expansion and its degree estimate hold
over $K$ in a fixed basis of $W$, and the actual split equivalence
transports the repeated-square evaluation to the original ambient
algebra. This proves the upper assertion.

#heading(level: 2, numbering: none)[Sharpness, independent of the basis
of $W$]
<sharpness-independent-of-the-basis-of-w>
Use the rational eight-dimensional example already constructed in the
preceding section, with $W$ of dimension six. On the line $e + t n$, the
$z$-coordinate of the third repeated square is
$ 4\(t + 2\)\(t + 1\)t^2 . $ Its fourth forward difference at zero is
96: $ p\(4\)- 4 p\(3\)+ 6 p\(2\)- 4 p\(1\)+ p\(0\)= 96 . $ Every
polynomial of degree at most three on that line has fourth difference
zero, as follows by evaluating the monomials of degrees zero to three.
If any basis of $W$, with $e,n$ fixed, furnished a cubic polynomial
coordinate description of this iterate, applying the original linear
$z$-coordinate to its output would give a linear combination of cubics
on the same line. The actual difference 96 rules this out. This argument
is also checked in the native algebra and proves sharpness as asserted.
The example has no weight-one idempotent over $bb(Q)$ since its quotient
coordinate evolves by $u mapsto u + 1$. In particular sharpness here
concerns the stated structural hyperplane class of literal iteration
maps; it is not a claim about an extra idempotent-restricted class or
the unrestricted companion question. This completes
the sharp-degree theorem.

= The minimum dimension for quartic plenary degree
<the-minimum-dimension-for-quartic-plenary-degree>
The sharp uniform degree bound now admits an exact dimensional
refinement. We retain the original hypotheses of the sharp uniform degree theorem,
including the fixed original generator and the chosen lift of the
one-dimensional quotient.

#block[
*Theorem (Minimum dimension for degree four).* If in addition $dim_K W lt.eq 5$, all the literal
polynomial coordinates in that theorem can be chosen of degree at most
three, in a single basis of $W$ over the original field. The rational
example of dimension eight has $dim W = 6$ and requires degree four in
every basis of $W$. Consequently the minimum possible dimension of $W$
at which the uniform degree-four bound is attained in the stated class
is six, and the minimum corresponding ambient dimension is eight. This
is a minimum over the stated class, not a claim of attainment over every
field.

]
A further case admits a dimension-independent cubic bound: if the chosen
quadratic factor $P\(T\)=\(T - r\)\(T - s\)$ has distinct roots in the
infinite ground field, $2 eq.not 0$, and $P\(B\)= 0$ in the normalized
table, every literal output coordinate has degree at most three. The
latter assertion does not require commutation of $A , B$.

We prove the theorem by sharpening (U1) to
$ upright("all words with at least three ") A & upright(" vanish on ") W , \
upright("all words with at least two ") A & upright(" annihilate ") w_0 . #h(1em) "(M1)" $
As in the preceding argument we may work over the algebraic closure in
the actual normalized table $a = 1 , d_0 = 0$, with $v , w = w_0$ as
generators of $W$ under $A , B$.

#heading(level: 2, numbering: none)[Repeated roots: triangular tests for
independence]
<repeated-roots-triangular-tests-for-independence>
Use the notation of (U2)--(U3), with $J = B - b I$. In the nonzero-cross
case all two-$A$ words vanish already. The scaled case $d\/s = 2$ has
the stronger three-$A$ operator and two-$A$ source coverage in the
preceding exact certificate inventory. It remains to refine the other
two normal forms.

The common invariant flag makes both $A , J$ strictly triangular in the
repeated-root case. Since $W$ has dimension at most five, every word of
length at least five in $A , J$ is zero. The contextual relations
(U2)--(U3) now have a shorter truncation than in the preceding universal
bound.

We use a simple independence test. Given vectors $V_1 , dots.h , V_h$ and
linear maps $L_i$ to any fixed vector space, if $L_i\(V_i\)eq.not 0$ and
$L_i\(V_j\)= 0$ for $j > i$, then the vectors are independent. Indeed
applying the first map to a relation forces the first coefficient to
zero, and iteration forces all coefficients to zero. Thus
$dim W gt.eq h$.

Put $z = A^2 w$ and suppose $z eq.not 0$. In the central form
$s = d = kappa = lambda = 0$, put $h = J z$. The contextual relations
imply $J h = 0$\; hence $pi z eq.not 0$ for the quotient
$pi : W arrow.r W\/chevron.l h chevron.r$: if $z$ were a multiple of
$h$, then $J z = h = 0$ and $z = 0$. Consider the following ordered
vectors and maps, where juxtaposition denotes composition:
#block(breakable:false)[#align(center)[#table(columns:3,align:center,inset:(x:4pt,y:2pt),stroke:none,[],[$pi J A J w != 0$],[$pi J A J w = 0$],[$V_1$],[$v$],[$v$],[$V_2$],[$w$],[$w$],[$V_3$],[$J v$],[$J v$],[$V_4$],[$A v$],[$J w$],[$V_5$],[$A J v$],[$A J v$],[$V_6$],[$z$],[$z$],[$L_1$],[$pi A^2 J$],[$pi A^2 J$],[$L_2$],[$pi J A J$],[$pi A J^2$],[$L_3$],[$pi A^2$],[$pi A^2$],[$L_4$],[$pi A J$],[$pi A J$],[$L_5$],[$pi A$],[$pi A$],[$L_6$],[$pi$],[$pi$])]] The contextual relations yield nonzero diagonal and zero
entries strictly above the diagonal in both columns of this
construction. In particular the first diagonal is nonzero after applying
$pi A^2 J$ to $v$, and the second diagonal is either the nonzero branch
test or the corresponding nonzero multiple of $pi z$ in the zero branch.
The last diagonal is precisely $pi z$. The full triangular certificates
are proved over the coefficient field, not by a numerical rank
computation.

For the scaled $d\/s = 0$ form we instead use the normalization of the
preceding section (writing $A , J , w$ for the scaled data). The operator
coefficient parameters are $\(s , d\)=\(1 , 0\)$, and the integer source
rows have parameters $\(0 , - 1\)$. The seven vectors and tests are
#block(breakable:false)[#align(center)[#table(columns:3,align:center,inset:(x:4pt,y:2pt),stroke:none,[$i$],[$V_i$],[$L_i$],[1],[$v$],[$4 A^3$],[2],[$w$],[$2 A J^2$],[3],[$A v$],[$4 A J$],[4],[$J v$],[$4 A^2$],[5],[$A w$],[$2 J^2$],[6],[$A^2 v$],[$4 A$],[7],[$z$],[$I$])]] All diagonal entries are $z$ or $- z$, and entries above the
diagonal are zero. We give the exact verification structure: the
operator rows (U2) can be multiplied on either side by words and applied
to the two generators, the vector rows (U3) can be multiplied on the
left by words, and every term of length at least five can be discarded.
The resulting contextual integer relations prove the required entries
and the generator annihilators below. The two new inventories are
#block(breakable:false)[#align(center)[#table(columns:4,align:center,inset:(x:4pt,y:2pt),stroke:none,[],[Contextual rows],[Targets],[Terms],[Central],[48],[46],[318],[Scaled $d/s=0$],[48],[48],[670])]] Their individual exact
identities are supplied by the `RankFiveQ1MinCentralIdentities1`--`6`
and `RankFiveQ1MinD0Identities1`--`6` source families, and the
diagonal/zero claims by `MinCentralDimension` and `MinD0Dimension` (with
the common prefix `RankFiveQ1`). For example, the central-form identity
$J^2 A^2 w = 0$ gives the quotient test used above. The native proof
uses only powers of two as invertible integer factors. Each identity is
an exact contextual linear combination, checked in the field module by
normalization.

The two tables contradict $dim W lt.eq 5$, forcing $A^2 w = 0$. In each
normal form the target identities now give every word of length at most
four with three $A$'s on $v$, and every such word with two $A$'s on $w$,
equal to zero. The short words are covered by explicit binary-word case
analysis in `MinCentralCoverage` and `MinD0Coverage`\; all longer words
vanish by the flag. Since $v , w$ generate $W$ under $A , J$,
concatenating a word with a generator word proves the operator
assertion. Scaling and replacing $J$ by $B - b I$ preserve the required
counts. This proves (M1) in both remaining repeated-root cases.

#heading(level: 2, numbering: none)[Distinct roots: at most one
nonsemisimple root]
<distinct-roots-at-most-one-nonsemisimple-root>
Let $P\(T\)=\(T - r\)\(T - s\)$, $r eq.not s$, $delta = r - s$, and put
$lambda_i = i + epsilon - 1$, $c_i =\(i - epsilon\)\(2 i - 1\)$. From
the earlier distinct-root argument we have $P\(B\)^2 = 0$,
$A\(W\)subset.eq L = ker P\(B\)$, $v in L$. The generalized root spaces
$G_r , G_s$ have nilpotent parts $J_i = B - i I$ with $J_i^2 = 0$. Write
$L_i = ker J_i$. On $L$ denote the diagonal blocks of $A$ by $X , Y$ and
the off-diagonal blocks by $U : L_s arrow.r L_r$, $V : L_r arrow.r L_s$.
The restricted coefficient identities give
$ X^2 = Y^2 = X U = Y V = 0 , #h(2em) c_r X = c_s Y = 0 . $ On the whole
space write $J = J_r xor J_s$ and $C_1 = B A + A B -\(r + s\)A$. In
block notation
$C_1 = delta\(X_(upright("full")) - Y_(upright("full"))\)+ A J$. In
particular $C_1 A|_L=0$, hence $C_1 A^2=0$ on $W$, and
$ A^2 C_1 = -\(r + s - 1\)A^3 , #h(2em) C_1\[A +\(B - epsilon I\)\(2 B - I\)\]= 0 ,  $
using the cubic and linear operator coefficients. The source polynomial
coefficients are those of
$ P\(B + t A\)\(y_0 + t y_1 + t^2 y_2 + t^3 y_3\)= 0 ,  $ where
$ y_0 = v #h(1em)  y_1 =\(2 B - I\)v + w #h(1em)  y_2 =\(B +\(epsilon - 1\)I\)w + 2 A v #h(1em)  y_3 = A w . $
The first vector coefficient gives $J_r w_r = - X v_r$,
$J_s w_s = - Y v_s$.

If $J_i eq.not 0$, monogenicity implies $G_i\/L_i$ is generated by the
residue of $w_i$: $A\(W\)subset.eq L$, $v in L$, and $B$ acts scalarly
on the quotient. Consequently $J_i w_i eq.not 0$, $"rank" J_i = 1$, and
$L_i$ has dimension at least two since the nonzero nilpotent diagonal
block acts there. A nonsemisimple root therefore requires at least three
dimensions. When both roots are semisimple, $P\(B\)= 0$\; the exact
restricted source calculation gives (M1) without any dimension bound
(the additional six native modules for this case establish the
dimension-independent refinement above). Indeed let $P_r , P_s$ be the
two eigenspace projections. Then $C_1 = delta\(X - Y\)$, $C_1 A = 0$
everywhere, $C_1 B = B C_1$, and the second restricted coefficient is
$A^2\(A + C\)= 0$, with $C =\(B - epsilon I\)\(2 B - I\)$. On a root of
nonzero $c_i$, the first coefficient and $C_1 A = 0$ force the diagonal
block to vanish, and the second implies $A^2 P_i = 0$. On a zero-$c_i$
root the second directly gives $A^3 P_i = 0$\; hence $A^3 = 0$. Also
$C_1 v = 0$, and the second source coefficient gives
$C_1 w + A^2 v = 0$. Applying $A$ yields $A X w = A Y w$. The block
relations put the two sides in opposite root spaces, so both vanish. It
follows that $A^2 P_i w$ lies in its own root space. The fourth source
coefficient now gives $lambda_i A^2 P_i w = 0$ separately for each root.
If $lambda_i = 0$ and $c_i = 0$, then $i = epsilon = 1\/2$, and the
other root has nonzero cross. The third source coefficient in this
exceptional case reduces to $A^2 P_i w = 0$, using $2 i - 1 = 0$ and the
vanishing square at the other root. Thus $A^2 P_r w = A^2 P_s w = 0$.
The restricted alternating block identities and the vanishing cube and
these two squares give all four projection-inserted three-$A$ operator
paths and all four two-$A$ seed paths equal to zero. Expanding
$B^j = r^j P_r + s^j P_s$ in arbitrary words then gives (M1), as checked
by the corresponding native gate lemmas.

Otherwise $dim W lt.eq 5$ permits only one nonsemisimple root, say $r$.
Put $u = v_r$, $t = X u eq.not 0$. Then $J w_r = - t$, $Y v_s = 0$. If
$G_s = 0$, the diagonal condition gives $A^2 L = 0$. The second source
coefficient gives $delta A w + delta\(r - epsilon\)A v = 0$. Thus
$A^2 w = 0$, and inserting $B = r I + J$ in words does not change the
conclusion, since $J A = 0$ and $A^2 J w = - A^3 v = 0$.

The only remaining splits of dimensions are $\(3 , 1\)$, $\(4 , 1\)$, and
$\(3 , 2\)$ for $G_r , G_s$. Their detailed coefficient eliminations are
as follows.

#heading(level: 2, numbering: none)[The one-dimensional second root.]
<the-one-dimensional-second-root.>
Use a basis vector $q$ of $G_s$, so $Y = 0$, and write
$v = u + nu q , med w = w_r + gamma q$. Let
$A u = t + alpha q , med A t = beta q , med A q = p in ker X$. Nilpotence
$A^4 = 0$ applied to $q$ implies $V p = 0$, hence $A p = 0$. The second
coefficient gives $ A w_r =\(epsilon - r\)t - alpha p\/delta + eta q . $
The fourth and fifth source coefficients imply
$ lambda_r\[\(epsilon - r\)beta q + eta p\]+ beta p = 0 , #h(2em)\(epsilon - r\)beta p = 0 . $
If $beta p eq.not 0$, the latter gives $epsilon = r$. The $r$-component
of the third coefficient is
$lambda_r delta X_(upright("full")) w_r +\(2 r - 1\)alpha p + eta p = 0$\;
with the second coefficient this forces $eta p = 0$, contradicting the
fourth coefficient. Thus $beta p = 0$. Using $c_r = 0$ and the fourth
coefficient gives $\(epsilon - r\)beta = 0$ when $beta eq.not 0$. When
$p eq.not 0$ it gives $eta p = 0$, except possibly $lambda_r = 0$\; in
that case $c_r = 0$ implies $r = epsilon = 1\/2$, and the third
coefficient again gives $eta p = 0$. Every two-$A$ root path on $w$ now
vanishes. All three-$A$ paths vanish as well: $X^2 = 0$ and
$dim L_r lt.eq 3$ imply $"im" X = K t$\; the first image from $L_r$ lies
in $K t + K q$, and subsequent images lie in the span of $beta q , p$
which $A$ annihilates. The initial $A$-image of $w_r$ is also contained
in the span of $t , p , q$. The nil part of a $B$ factor can only
introduce $- t$ from $w_r$, and $A^2 t = 0$. These arguments cover both
dimension splits $\(3 , 1\) , \(4 , 1\)$.

#heading(level: 2, numbering: none)[The two-dimensional second root.]
<the-two-dimensional-second-root.>
Here $L_r = chevron.l u , t chevron.r$. Write $U q = f\(q\)t$ for a
linear functional $f$ on $G_s$, and use
$A u = t + z_1 , med A t = z_2 , med A q = f\(q\)t + Y q$. Then
$Y z_1 = Y z_2 = 0$, $f\(z_2\)= 0$ by $A^4 t = 0$. Put $h = f\(z_1\)$.
The second source coefficient gives
$ A w_r = b t + c #h(1em)  b = epsilon - r - h\/delta #h(1em)  f\(v_s\)z_2 = delta Y w_s . $
The third through fifth coefficients in root components give
$ lambda_r delta b +\(2 r - 1\)h + f\(c\)+ f\(Y w_s\) & = 0 , \
\[\(r - epsilon + b\)+\(2 s - 1\)f\(v_s\)+ f\(w_s\)\]z_2 + Y c - delta lambda_s Y w_s & = 0 , \
lambda_r f\(c\)+ lambda_s f\(Y w_s\) & = 0 , \
\[lambda_r b + lambda_s f\(w_s\)+ 2 h\]z_2 + lambda_s Y c & = 0 , \
f\(Y c\)= 0 , #h(2em)\[f\(c\)+ f\(Y w_s\)\]z_2 & = 0 . $ For
$Y eq.not 0$, the two scalar crosses vanish, so the distinct roots are
$epsilon$ and $1\/2$\; both $lambda_r , lambda_s$ are nonzero. The linear
operator coefficient evaluated at $w_r$ gives $Y c = 0$. If $z_2 = 0$,
the second and fourth coefficients force $Y w_s = 0 , f\(c\)= 0$. If
$z_2 eq.not 0$, then $"im" Y = ker Y = K z_2$ and $f\(z_2\)= 0$. Thus
$h = f\(v_s\)= 0$, $Y w_s = f\(w_s\)= 0$\; the fifth and fourth
coefficients give $f\(c\)= b = 0$.

For $Y = 0 , z_2 = 0$, the fourth coefficient gives $lambda_r f\(c\)= 0$.
If $lambda_r = 0$, the third coefficient and $c_r = 0$ give the same
conclusion $f\(c\)= 0$. For $Y = 0 , z_2 eq.not 0$ the second and third
coefficients give $f\(v_s\)= 0 , f\(w_s\)= h\/delta$\; the fourth gives
$h =\(r - epsilon\)lambda_r$. If $h eq.not 0$, this forces $r = 1\/2$
and $lambda_r eq.not 0$, so $f\(c\)= b = 0$. Then $delta = r - epsilon$,
that is $s = epsilon$. The cubic operator identity applied to $u$ would
give $0 = -\(r + s - 1\)h z_2$, impossible because
$epsilon eq.not 1\/2$. Hence $h = 0$, and the same coefficients give
$f\(w_s\)= b = f\(c\)= 0$. These exhaust the cases. In every case the
two-$A$ root components on $w$ vanish: from $w_r$ the first $A$ gives
$b t + c$ with $b z_2 = f\(c\)= Y c = 0$, whereas from $w_s$ it gives
$f\(w_s\)t + Y w_s$, whose two-$A$ components also vanish. All three-$A$
components vanish on $u , t , G_s$, by
$Y z_1 = Y z_2 = f\(z_2\)= h z_2 = 0$ and the conclusions on $f\(Y q\)$
when $z_2 eq.not 0$. The extra generalized-root term $J w_r = - t$ is
harmless because $A^2 t = 0$. Between $A$'s, $B$ acts scalarly on the
root components, so the conclusions hold for all words and not just for
successive powers of $A$. This proves (M1) in the final distinct-root
case.

#heading(level: 2, numbering: none)[Descent and exactness]
<descent-and-exactness>
The word-to-degree argument after (U1) now gives degree at most three:
sources of degree at most one admit at most two surviving $A$'s, and the
quadratic seed at most one. Undoing the normalization replaces the
normalized quadratic seed by $a_0^2 w_0 + 2 a_0 A d_0$\; the extra term
is killed by the three-$A$ operator assertion. The proven homogeneous
scalar extension preserves rank and generation even for finite ground
fields of characteristic different from two and three. Word annihilation
descends by injectivity of the extension, so the polynomial
representation over the original field follows. The degree-four rational
example and its nonzero fourth difference on $e + t n$ from the
preceding section attain the bound at $dim W = 6$, proving the minimum.
Its quotient coordinate is a translation and it has no weight-one
idempotent; in particular we do not assert sharpness for an additional
idempotent hypothesis in the companion paper.

The native terminal is `RankFiveQ1MinUniversalDegree.`
`ambient_degree_three_small_any_field`\; the independent witness theorem
is `IndependentQ1MinUniversalAudit.` `exact_six_witness`. The 55 new
native modules (191 standard/subset axiom reports, ten in the final
independent audit) incorporate the earlier repeated-root subset
unchanged. The preceding six semisimple modules also have their own
independent import audit. The combined formal source comprises 281
modules, not a separate claim about arbitrary train algebras.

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
standard foundational axioms of Lean. The 42 additional modules bring the native development to 61 sources: six Suttles obstruction, eighteen small-ideal geneticity, five arbitrary-field transport, four signed plenary bounds and nine sharp-three refinement. Added terminal declarations include `RankFiveSuttlesOriginal.no_suttles_subquotient`, `RankFiveDimThreeOriginal.original_genetic_closed`, `RankFiveFieldOriginal.original_dim_three_after_algebraicClosure`, `RankFivePlenaryBridge.flag_plenary_degree`, `RankFivePlenaryBound.rank_five_dim_three_plenary_bound`, `RankFiveSharpThreeObstruction.monogenic_dim_three_square`, `RankFiveSharpThreeBound.monogenic_dim_three_degree` and the rational witness in `RankFiveSharpThreeWitness`. The next 25 modules prove the six-letter operator-word annihilation and its ambient arbitrary-field transport, and eleven more modules verify the dimension-six ideal lower example, bringing the native closure to 97 sources. The final ambient plenary result is `RankFiveQ1AnyFieldDegree.ambient_degree_seven_any_field`.

The further 17 distinct-root and 106 repeated-root/transport/lower-bound modules bring the complete checked development to 220 native sources. The exact original-ground-field upper theorem is `RankFiveQ1SharpFourDegree.ambient_degree_four_any_field`, and the lower theorem is `RankFiveQ1SharpFourLineLower.no_cubic_any_basis`. The repeated-root increment includes 165 standard/subset axiom reports, including 37 fresh independent checks. The branch controls are literal rational monogenic tables for each case.

#emph[Proof artifact.] #link("https://github.com/zycxfyh/math-public/tree/09147ee6772aae3827e81d1aaedcf01cbe706aa7/lean/p036-rank5-squarezero")[Immutable Lean source and replay instructions.]

The two geneticity theorems answer restricted instances of Question 5.13; the degree bounds answer restricted instances of the companion Question 9.3. Neither general question is implied by these results.

#bibliography(("references.bib"))
