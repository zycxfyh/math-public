# A Taylor obstruction to strict Koszul presentations

[Original question](https://arxiv.org/html/2612.39843v1#S5.SS3.Thmtheorem9) · [Definition 5.1.3](https://arxiv.org/html/2612.39843v1#S5.SS1.Thmtheorem3) · [Native source-facing verification](P032-ORIGINAL-SOURCE-PUBLIC-VERIFICATION.json) · [Earlier replay scope](P032-TAYLOR-PUBLIC-VERIFICATION.json) · [Checksums](SHA256SUMS)

This source-only project answers Question 5.3.9 of Kalir, Pollicove and Watson
negatively by a concrete characteristic-zero example. The final Lean theorem
[P032Taylor.original_rational_Koszul_and_no_globalStrict](P032OriginalSourceCounterexample.lean#L19)
combines an explicit Koszul derived-fibre witness with exclusion of a broader
class of global strict-presentation necessary conditions for the identical
local quotient. The source-facing bridge uses actual differential, binary and
unary data, not independently supplied low-degree projections. The mathematical
relation to their definition is stated below; we do not formalize the entire
higher A∞ theory.

## The quotient

Put $k=\mathbb Q$, $R=k[x,y,z]_{(x,y,z)}$, $\mathfrak m=(x,y,z)R$ and
$S=R/(x^2,y^2,xyz)$. These are Noetherian local rings containing the
rationals. Consider the natural surjection $R\to S$.

The monomials $x^2,y^2,xyz$ have a strictly largest exponent in $x,y,z$,
respectively. The proof of [Briggs, Cameron, Letz and Pollitz, Proposition 3.22](https://doi.org/10.1017/fms.2025.21)
applies after localization. Here are the details needed in this case.

Use the Taylor basis $e_i,e_{ij},e_{123}$ with pairs ordered $12,13,23$.
The minimal free resolution has ranks $1,3,3,1$. Its matrices are

$$
d_1=\begin{pmatrix}x^2&y^2&xyz\end{pmatrix},\quad
d_2=\begin{pmatrix}-y^2&-yz&0\\x^2&0&-xz\\0&x&y\end{pmatrix},\quad
d_3=\begin{pmatrix}z\\-y\\x\end{pmatrix}.
$$

For any subset $B$ let $q_B$ be the lcm of its monomials and $q_\varnothing=1$.
Inside the exterior DG algebra over the fraction field, with $du_i=1$,
take $e_B=q_Bu_B$. This gives the indicated differential and, for disjoint
sets, the product coefficient $\pm\gcd(q_A,q_B)$. Overlaps give zero.
To check exactness before localization, fix a monomial $M$. Its strand is
the augmented simplex on the generators dividing $M$, with basis
$(M/q_B)e_B$. When there are no vertices the augmentation is an isomorphism
to the quotient strand. Otherwise adjoining a fixed vertex contracts the
strand. Localizing preserves exactness. The Lean proof also verifies the
kernels directly by divisibility and cancellation in the local ring.

## The Koszul property

This free DG resolution computes the derived fibre. All entries of its
differential are in $\mathfrak m$, so the fibre is formal. In
$H=\operatorname{Tor}^R(S,k)$ the only nonzero positive products of basis
elements are $ab=u=-ba$ for $a=\bar e_1$, $b=\bar e_2$, $u=\bar e_{12}$.
In particular $\bar e_{12}\bar e_3=0$ since the coefficient is $xy$.

For an explicit linear resolution give $u$ weight two and the six other
positive basis elements weight one. Let $U$ be their span. In $U^{\otimes n}$
take $C_n$ to be the common kernel of multiplying adjacent letters, with
$C_0=k$ and $C_1=U$. Equivalently the coefficients at the words $l\,ab\,r$
and $l\,ba\,r$ agree for every prefix $l$ and suffix $r$. Write $p_i$ for
extracting the initial letter $i$. For $n\ge 1$ a row $(t_i)$ of elements
of $C_n$ belongs to $C_{n+1}$ precisely if $p_b t_a=p_a t_b$.
Thus $p_b$ is onto in every positive length by induction. At length one use
$b$. At the next length choose $t_b$ arbitrarily and solve for $t_a$
using surjectivity one step earlier.

In $H\otimes C_n$ multiply the first letter into the $H$ factor.
The adjacent conditions give a complex. In total weight $s\ge2$ it is

$$
0\longrightarrow C_s\longrightarrow U\otimes C_{s-1}
   \longrightarrow ku\otimes C_{s-2}\longrightarrow 0.
$$

The middle kernel is $C_s$ by the row description. The last map is onto
because $a\otimes t$ maps to $u\otimes p_b t$. Weights zero and one are
exact by augmentation and the identity. This minimal resolution is linear.
Hence $R\to S$ is Koszul in [Definition 5.1.1](https://arxiv.org/html/2612.39843v1#S5.SS1.Thmtheorem1).

## Why no strict presentation can exist

Assume there is a strict presentation on a minimal resolution
$A=T_R(V)/(W)$, with $W\subset V^{\otimes 2}$. The auxiliary tensor
length splits off $V$ as a graded module. Its product agrees with the
actual binary operation **on the fibre** by [KPW, 5.1.2](https://arxiv.org/html/2612.39843v1#S5.SS1.Thmtheorem2)
and [BCLP, Theorem 7.1(ii)](https://doi.org/10.1017/fms.2025.21).
Since $H_0=k$, we have $V_0=0$. Length at least two gives exactly $H_+^2$
in the fibre. Thus $\bar V_i$ complements $(H_+^2)_i$ for every positive
homological degree $i$.

The product computation gives $\dim_k(H_+^2)_2=1$ and $(H_+^2)_3=0$.
It follows that $V_2$ is a free rank-two summand of $A_2$ and $V_3=A_3$
by Nakayama. The unary condition in Definition 5.1.3 forces
$d_3(A_3)\subseteq V_2$. In bases adapted to this summand the single column
of $d_3$ can have at most two nonzero entries. Invertible row and column
operations preserve the ideal generated by all entries, in both directions.
Minimal resolutions over the local ring are chain isomorphic. The actual
entry ideal is $\mathfrak m$ and needs three generators because
$\dim_k\mathfrak m/\mathfrak m^2=3$. This is a contradiction.

## From a hypothetical presentation to the Lean statement

The outer negative theorem is **no_rational_presentation** in
[P032Rational.lean](P032Rational.lean). Its quantifiers range over all
finite projective modules in the first three positive degrees, all
differentials satisfying **Beginning** and the specified augmentation,
and arbitrary modules of letters in those degrees. It takes no basis,
Betti numbers, comparison maps or projections as input.

Here is the dictionary for the published definitions.

1. Use the unit in degree zero to identify $A_0$ with $R$. The augmentation
   is the quotient map in this identification. A minimal free resolution
   gives **Beginning**. Exactness gives $\ker d_i=\mathrm{im}\,d_{i+1}$.
   Minimality puts that image inside $\mathfrak m A_i$ for $i=1,2,3$.
   Degree four need not be zero in this input.
2. Write $U,V,W$ for the *letters* in homological degrees one, two and
   three in the Lean code. Here $W$ names letters, while the relation
   submodule in the paper is called **rel** in the code. Put
   $T_2=V\oplus(U\otimes_R U)$. In degree two the word map from $T_2$
   is onto, with kernel $0\oplus\mathrm{rel}$. Indeed all relations have
   tensor length two and all letters have positive homological degree.
   In degree three the images of $W$, $U\otimes_R T_2$ and $V\otimes_R U$
   together generate. The middle term includes the three-letter words.
   We require no information on the kernel in degree three.
3. **ChainProduct** uses only the arity-two Leibniz rule in the indicated
   degrees. Use the product and its graded opposite. The Koszul sign on
   reversing a degree-one and a degree-two input is positive. The unit
   condition in degree zero is required only after reduction. The three
   **concat** fields express the agreement of word multiplication and
   these products modulo $\mathfrak m$ on the corresponding pure tensors.
4. These data constitute **WordData**. **LowPresentation** adds just the
   inclusion $d_3(W)\subseteq V$ on their images, a consequence of the
   unary clause in Definition 5.1.3. This explains why any strict
   presentation of the published kind supplies the inputs ruled out here.

**rational_boundary** is a control at exactly this interface. It exhibits
a beginning with the right augmentation and actual **WordData** on it,
using $U=R^3$, $V=R^2$, $W=R$. It rules out **LowPresentation** for the
same modules and beginning. The construction of the word maps and the
two binary operations is in [P032Witness.lean](P032Witness.lean).

## What Lean derives

* **comparison** constructs the chain isomorphisms in degrees one through
  three. Each step compares surjections onto the same image. Projectivity
  gives a lift and Nakayama's lemma makes it surjective. A section of the
  lift is surjective by the same argument. Transport of products, word
  maps and congruences along these isomorphisms is checked in
  [P032Transfer.lean](P032Transfer.lean).
* The arity-two chain rule gives the equations in **Pairing**. In degree zero
  use the scalar $m_2(1,1)$, which reduces to one in unit-preserving
  coordinates. Left and right multiplication by the degree-zero generator
  may be different chain maps. Use the graded opposite product for the
  reversed order. **all_pairings** proves the fibre product comparison
  without assuming associativity of the candidate maps.
* **Words.projections** constructs both maps from the word data. The first projection
  kills binary products after reduction. The difference of the second
  projection from the identity is decomposable on the fibre, hence in the
  span of the two orders of mixed products. The unary closure condition
  says the degree-two projection fixes the differential of every
  degree-three projected vector. These are precisely the three conditions
  used in **SplitData**. They omit idempotence as a separate hypothesis.
* **no_rational_split** rules out such data for the specified localization.
  In row form a functional $\lambda$ annihilating $(zt,-yt,xt)$ must
  satisfy $\bar t\,\overline{\lambda(e_{12})}=0$ by reducing the relation
  modulo $(x,y)$. The proposed projections force both factors to equal one.
  The two controls in [P032Bridge.lean](P032Bridge.lean) show why the fibre
  tests and the unary condition are both needed.
* **no_rational_hyperplane** verifies the alternative rank argument directly.
  After **any** linear isomorphism in degree two, a surjection onto the
  coefficient ring is nonzero on the image of every nonzero top vector.
  Indeed, the regular sequence relations force every row killing the column
  to reduce to zero on the entire module. A projection onto a free rank-one
  complement would be surjective. This argument is independent of the
  product comparison.

| File | Checked statement or role |
| --- | --- |
| [P032TaylorCore.lean](P032TaylorCore.lean) | Syzygies, DG identities, fibre and arbitrary linear projections |
| [P032Taylor.lean](P032Taylor.lean) | Actual localized polynomial ring, proper ideal, quotient and exact resolution |
| [P032Products.lean](P032Products.lean) | Low-degree comparison for arbitrary binary chain operations and the split obstruction |
| [P032Fibre.lean](P032Fibre.lean) | Short exact sequence in every weight $n+2$ for six letters |
| [P032Bridge.lean](P032Bridge.lean) | Rational obstruction, rational identities and hypothesis controls |
| [P032Covers.lean](P032Covers.lean) | Uniqueness of finite minimal projective covers via Nakayama's lemma |
| [P032Coordinates.lean](P032Coordinates.lean) | Comparison with any competing minimal beginning |
| [P032Words.lean](P032Words.lean) | Derivation of both projections from the tensor word maps |
| [P032Transfer.lean](P032Transfer.lean) | Transport and the universal low-degree obstruction |
| [P032Witness.lean](P032Witness.lean) | Explicit word data before unary closure is imposed |
| [P032Rational.lean](P032Rational.lean) | Rational nonexistence theorem and non-vacuity test |

## Source-facing closure

The original eleven modules are unchanged. The added positive modules build
the actual native projective resolution, Taylor DG algebra, base-changed
algebra, zero differential and bigraded minimal free resolution.
[actual_BCLPSourceKoszul](P032OriginalSourceKoszul.lean) assembles a specialized
source-facing witness for the actual quotient, using the sufficient
criterion in Briggs, Cameron, Letz and Pollitz, Definitions 2.1, 2.4, 2.6,
Remark 2.7, Proposition 3.22 and Theorem 7.1(ii).

On the strict-presentation side,
[P032OriginalGlobalStrict.lean](P032OriginalGlobalStrict.lean) constructs the
actual arity-two restrictions and minimal resolution prefix from one global
differential and binary operation. The residue-field comparison is induced by
actual grade retractions; the scalar augmentation normalization is derived.
[P032OriginalUnaryRestriction.lean](P032OriginalUnaryRestriction.lean)
projects an arbitrary output of the source unary condition
$m_1(V_{\geq2})\subseteq V$ into the correct homogeneous generator summand.
The final universal exclusion therefore requires only conditions necessary for
the original definition, and does not assume the low-coordinate obstruction as
an input.

The final theorem is tied to this concrete rational quotient. It excludes even
the weaker relevant global presentation data and hence excludes every original
strict presentation satisfying those necessary conditions. It is not a generic
formalization of full higher A∞ objects, nor a generic DGA
model-category-independence theorem. Earlier characteristic-two examples and
the dominant monomial criterion are prior work. No endorsement is asserted.

The active group has eleven inherited and thirty-one newly verified successful
Lean modules, with 104 registered declarations (nine inherited and ninety-five
new). The local native verification records 96 new audited declarations in
total, including a superseded intermediate conjunction not included in the
active group. The two [negative-control sources](controls/) contain four
literal false statements and are stored as text, outside successful builds.
Exact native evidence and source hashes are given in the
[verification record](P032-ORIGINAL-SOURCE-PUBLIC-VERIFICATION.json) and
[negative-control record](P032-NEGATIVE-VERIFICATION.json). Historical candidate
headers in the byte-exact verified sources are retained for provenance; the
verification record is authoritative for native status. GitHub Linux replay
is separate from Windows native verification; no Windows proof object is
published or treated as a Linux cache.

The [retired earlier group](https://github.com/zycxfyh/math-public/tree/e0478feb4e53861f33d950fd609c61d75974980e/lean/p032-radical-matrix-signed-words)
has separate historical scope and supplies no lemma to this proof.

## Attribution notice

Independently written, AI-assisted Lean sources and mathematical argument. [Kalir, Pollicove and Watson](https://arxiv.org/abs/2612.39843v1) posed Question 5.3.9. [Briggs, Cameron, Letz and Pollitz](https://doi.org/10.1017/fms.2025.21) give the dominant monomial case, the Taylor algebra description and the presentation conditions. No third-party source or paper text is reproduced. No endorsement claim.

Historical Taylor qualification: the [accepted PR36 source manifest](https://github.com/zycxfyh/math-public/blob/7b713e0c399ef4651827e0ebacad303f12015f19/lean/p032-taylor-obstruction/SHA256SUMS) belongs to the [original Taylor verification receipt](https://github.com/zycxfyh/math-public/blob/7b713e0c399ef4651827e0ebacad303f12015f19/lean/p032-taylor-obstruction/P032-TAYLOR-PUBLIC-VERIFICATION.json). Later source-facing work and current explanatory documentation have their own manifest; the historical receipt and accepted original source bytes remain unchanged.
