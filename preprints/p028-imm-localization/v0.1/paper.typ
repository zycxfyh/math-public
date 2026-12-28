#set page(paper:"a4",margin:(x:23mm,y:18mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(105))[RESEARCH MANUSCRIPT · 28 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10pt,lang:"en")
#set par(justify:true,leading:0.53em)
#set heading(numbering:"1.")
#set math.equation(numbering:"(1)")
#align(center)[#text(20pt,weight:"bold")[Localization fails for finitely generated image multiplication modules]
#v(6pt)
Research manuscript · Version 0.1]
*Abstract.* For any field and any integer $d>=2$, we construct a faithful module with exactly $d$ minimal generators that is image multiplication (IMM) but loses this property after localization. The ring consists of eventually constant sequences over the field. Pointwise relations follow a repeating hyperplane frame, forcing every original endomorphism to be scalar while the localized module becomes a vector space of dimension $d$. The canonical localization comparison for endomorphisms has image of codimension $d^2-1$. The $d+1$ hyperplanes in the construction are optimal for forcing scalar endomorphisms by kernel invariance, even if singular endomorphisms are allowed. This gives a negative answer to Problem 9.2 of Leoreanu-Fotea and Cumpăratu, and includes a Boolean-ring counterexample. The constructions and sharpness are verified in Lean.

*Keywords:* image multiplication modules; localization; finite presentation; endomorphisms; projective frames.

= Introduction

For a commutative ring $R$, an $R$-module $M$ is called image multiplication (IMM) if each $R$-linear endomorphism $f$ has image $I M$ for some ideal $I$ of $R$. Leoreanu-Fotea and Cumpăratu @imm, Theorem 4.6, prove that for finitely presented modules this property passes to every localization. They ask in Problem 9.2 whether finite generation suffices.

Finite presentation is the classical hypothesis under which localization of an internal Hom module agrees with the Hom module after localization; see @stacks, Lemma 10.10.2. This comparison motivates finding a finitely generated module whose endomorphisms become much less constrained after localization. We construct an explicit family with a precisely quantified deficit.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* Let $k$ be any field and $d>=2$ an integer. There exist a commutative $k$-algebra $R$, a faithful finitely generated but not finitely presented $R$-module $M_d$ with minimum number of generators $d$, and a multiplicative set $S$ such that:

- $op("End")_(R) (M_d)$ consists exactly of scalar multiplications by $R$. In particular $M_d$ is IMM.
- $S^(-1) R tilde.eq k$ and $S^(-1) M_d tilde.eq k^d$; this localized module is not IMM.
- The canonical comparison from the localized endomorphism module to $op("End")_(k) (k^d)$ has scalar image of codimension $d^2-1$.
- When $k=FF_2$, the coefficient ring $R$ is Boolean.
]
The mechanism separates constraints at each finite coordinate from those ultimately visible at the tail.

= The hyperplane constraint

Let $E=k^d$. For $1<=i<=d$ define $ell_(i) (x)=x_i$ and let $ell_(d+1)(x)=sum_(i=1)^d x_i$. Put $H_i=op("ker")(ell_i)$. These $d+1$ hyperplanes have common intersection zero.

*Lemma 2.* Any linear endomorphism $A$ of $E$ preserving every $H_i$ is scalar.

If $A H_i subset.eq H_i$ for the coordinate kernels, its matrix is diagonal: the $i$th output coordinate can depend only on $x_i$. For any two standard basis vectors $e_i,e_j$, the difference $e_i-e_j$ lies in the sum-form kernel. Preservation of this kernel yields equality of the two corresponding diagonal entries. Thus all diagonal entries agree. This proof works in every characteristic and does not require $A$ to be invertible. It is related, on the dual space, to the classical projective-frame uniqueness for invertible transformations (see @hitchin, Theorem 3).

*Lemma 3.* In dimension $d>=2$, no indexed family of at most $d$ covectors forces all linear maps preserving their kernels to be scalar, even when zero or repeated covectors are allowed.

If the covectors do not span $E^*$, their common kernel contains a nonzero vector $v$. Choose any nonzero functional $lambda$ on $E$; the rank-one map $x mapsto lambda(x)v$ has image in the common kernel and hence preserves each kernel. It is nonscalar since $1<d$. If the covectors span $E^*$ and their number is at most $d$, they are a basis. In the corresponding dual coordinate system a rank-one coordinate projection preserves every coordinate kernel and is nonscalar. This proves sharpness for this specific mechanism: $d+1$ constraints suffice and $d$ do not.

= A quotient of the eventually constant sequence ring

Define
$ R={r in k^NN | r " is eventually constant"} $
with coordinatewise addition and multiplication, and let $epsilon:R arrow k$ send a sequence to its eventual value. Every element of $R^d$ may be viewed as an eventually constant sequence of vectors from $E$.

Cycle through the above frame using $i(n)=1+(n mod (d+1))$ for $n in NN$, and impose the coordinatewise relations
$ K={v in R^d | v(n) in H_(i(n)) " for every " n}, quad M_d=R^d "/" K. $ <quot>
This is an $R$-submodule. Since every hyperplane recurs arbitrarily far out, an eventually constant vector in $K$ has tail in their common intersection and hence has tail zero. Conversely the allowed finite-support vectors lie in $K$. In particular, for each $n$, the coordinate quotient is $E "/" H_(i(n))$, a one-dimensional $k$-space.

The quotient is generated by the images of the standard $d$ free generators. It is faithful: if a scalar sequence kills the quotient, then each of its coordinate entries acts as zero on the corresponding nonzero coordinate quotient, hence all entries vanish. More explicitly, one can test the scalar with a vector supported at the coordinate in question and having nonzero value under the corresponding covector.

The relation module $K$ is not finitely generated. Any finite list of its elements has a common finite support bound, and their $R$-span still vanishes outside that bound. But each coordinate $n$ has nonzero allowed vectors because the dimension of $H_(i(n))$ is $d-1>=1$. A vector supported at such a coordinate gives an element of $K$ outside the span. As the kernel of a surjection from a finite free module, $K$ would be finitely generated if $M_d$ were finitely presented.

= Scalar rigidity of the quotient module

Let $f:M_d arrow M_d$ be any $R$-linear endomorphism. Choose arbitrary lifts of the images of the $d$ free generators to $R^d$. They define a matrix $A$ over $R$ lifting the endomorphism, with $A K subset.eq K$.

Fix a coordinate $n$. Every vector supported there with value in $H_(i(n))$ belongs to $K$, so the matrix $A(n)$ preserves $H_(i(n))$. Its induced endomorphism on the one-dimensional space $E "/" H_(i(n))$ is multiplication by some scalar $r_n in k$.

The finitely many entries of $A$ stabilize, so $A(n)$ equals a single tail matrix $A_infinity$ for all sufficiently large $n$. Every hyperplane occurs arbitrarily far out. Therefore $A_infinity$ preserves all $d+1$ hyperplanes, and Lemma 2 gives $A_infinity=c I$ for a certain $c in k$. It follows that $r_n=c$ for all sufficiently large $n$. The sequence $r=(r_n)$ lies in $R$.

For any vector $v in R^d$, the coordinatewise difference $A(n)v(n)-r_n v(n)$ lies in the prescribed hyperplane. Thus $A v-r v in K$, and $f$ is multiplication by $r$ on the quotient. Every scalar defines such an endomorphism, and faithfulness makes this scalar representation unique. Hence
$ op("End")_(R) (M_d) tilde.eq R $
canonically by scalar multiplication. The image of any endomorphism is $(r) M_d$, proving IMM.

= Localization and exact deficit

Let $S={r in R | epsilon(r)=1}$. It contains the tail masks $e_N$, which are zero in coordinates below $N$ and one at and above $N$; these are idempotents. Multiplication by a sufficiently late $e_N$ annihilates any finite-support sequence.

The tail map $epsilon$ makes $k$ the localization of $R$ at $S$. Indeed $epsilon(S)={1}$, every element of $k$ is represented by a constant sequence, and any two sequences with the same tail are equalized by a tail mask in $S$. These are the localization conditions. Likewise the map
$ tau:M_d arrow E, quad tau([v])="eventual value of " v $
is well defined because every relation in $K$ has tail zero. The constant vector sequences give surjectivity, and equality of the tails again implies equality after multiplication by a suitable mask. Thus $tau$ is the actual module localization over $S^(-1) R=k$.

As a $k$-vector space of dimension at least two, $E$ is not IMM. A projection onto one coordinate line has nonzero proper image, while a field has only the ideals zero and the whole field. This gives the desired counterexamples. When the field is binary, each coordinate scalar is idempotent, so the ring $R$ is Boolean.

== Minimal generators

A surjection from $R^m$ onto $M_d$ would localize to a surjection from $k^m$ onto $k^d$. Dimension forces $m>=d$. The quotient map in @quot gives exactly $d$ generators, as claimed.

== The endomorphism comparison

The canonical scalar identification above implies that the localization of the endomorphism module of $M_d$ is $k$. The natural comparison to the endomorphisms of the localized module is
$ S^(-1) op("End")_(R) (M_d) arrow op("End")_(k) (E), quad c mapsto c I. $
Under the identification with $R$, this map commutes with localization of each original endomorphism: the scalar $r$ acts on the tail by $epsilon(r)$. Since the localization map $tau$ is surjective, this extension is unique.

The scalar subspace has dimension one, while $op("End")_(k) (E)$ has dimension $d^2$. Accordingly the comparison's image has codimension $d^2-1$, is not surjective, and its missing maps include a rank-one projection. This realizes exactly the failure in endomorphism localization that finite presentation prevents. The proof does not imply a universal lower bound on the number of constraints in arbitrary IMM constructions; Lemma 3 concerns kernel-preserving linear endomorphisms of a $d$-dimensional vector space.

= Formal proof and reproducibility

The Lean development uses native Mathlib subrings, submodules, module quotients, linear maps, and actual `IsLocalization` and `IsLocalizedModule` interfaces. It verifies the original endomorphism-image condition, faithfulness, absence of finite presentation, exact generator rank, and the comparison through the actual localized endomorphism module. The formal sharpness theorem allows zero and repeated input covectors.

The initial six modules establish the counterexample and Boolean specialization; five further modules prove the arbitrary-rank result and native comparison. The independent imports record 21 and 9 standard-axiom reports respectively, with five additional incremental controls. The proof uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The principal native declarations are:
- `IMM28.original_problem_9_2_negative`
- `IMM28.GeneralRank.original_problem_9_2_arbitrary_rank`
- `IMM28.GeneralRank.exact_free_generator_rank`
- `IMM28.GeneralRank.native_end_localization_deficit`
- `IMM28.GeneralRank.at_most_d_not_rigid`

The artifact metadata provides the exact public proof revision, source digests, actual kernel verification and pinned replay instructions. The counterexample answers Problem 9.2 in @imm without a finite presentation assumption; the scalar rigidity argument identifies why in this family localization changes the IMM property.

#bibliography("references.bib",style:"ieee",title:"References")
