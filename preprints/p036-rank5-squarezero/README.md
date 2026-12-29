# Monogenic rank-five principal train algebras: a codimension-one square-zero ideal

Let K be a field of characteristic different from two and three, V a finite-dimensional K-vector space with a genuine commutative K-bilinear multiplication m and multiplicative linear weight omega. Assume that the algebra is generated under arbitrary nonassociative products by a weight-one element E, and satisfies a principal train identity of rank at most five. Write N=ker omega. In addition assume an E-stable subspace W of N with W*W=0 and N*N contained in W, and dim(N/W)=1. The native theorem uses an explicit complement vector to express this last condition. Over the algebraic closure L of K, it constructs an L-bilinear algebra model of the same dimension, an injective spanning K-to-L semilinear map preserving multiplication, weight and E, and an actual Gonshor canonical basis with the image of E as its first weight-one vector. The reversed weight-zero indexing in the native flag gives exactly the triangular conditions of Definition 2.2. No infinite-field premise is required in the stated restricted theorem. This proves the codimension-one square-zero-ideal subcase of Question 5.13, not the arbitrary q>=2 or unrestricted rank-five claim.

Prior context: Dmitri Piontkovski and Fouad Zitan,
[*Monogenic principal train algebras need not be genetic*](https://arxiv.org/html/2612.40145v1),
Question 5.13, Definitions 2.1 and 2.2, and Remark 2.5.
Their paper gives geneticity in dimension at most four and establishes
the rank gap; its earlier rank-four monogenic result is credited to
López-Sánchez and Rodríguez Santa María (1996). Their rank-six and
rank-seven non-genetic monogenic counterexamples refute Holgate's
unrestricted assertion, not this rank-five subcase. The present theorem
has a separate square-zero ideal hypothesis, works at every finite
dimension meeting that hypothesis and allows arbitrary fields of the
specified characteristic. It is a scoped native result, not a claim
of first priority, not the general Question 5.13, and does not classify
all rank-five algebras.

## Native formal artifact

- [Literal original principal train and rank definitions](../../lean/p036-rank5-squarezero/RankFiveAmbientRank.lean).
- [Original generator and stable square-zero hypotheses](../../lean/p036-rank5-squarezero/RankFiveOriginal.lean).
- [Native algebraic-closure extension and final canonical basis](../../lean/p036-rank5-squarezero/RankFiveCanonical.lean).
- [Independent audit](../../lean/p036-rank5-squarezero/IndependentRankFiveAudit.lean), [verified scope and pinned replay](../../lean/p036-rank5-squarezero/README.md), and [actual verification](../../lean/p036-rank5-squarezero/VERIFICATION.md).

- [Geneticity of monogenic principal train algebras of rank at most five with a square-zero hyperplane in the weight-zero ideal, v0.1 (PDF)](v0.1/paper.pdf) · [version and sources](v0.1/VERSION.md).

## A separate codimension-two obstruction

For a separate codimension-two obstruction, let K be a field of characteristic different from two and three, U = K^2 in the specified coordinates, and W a K-vector space. Use the literal bilinear metabelian product formula on K x (U x W) and the first-coordinate weight. If the weight-one element (1,0,0) generates the algebra and its principal train rank is at most five, then the Suttles pencil [[0,x,0],[y,0,-x],[0,y,0]] cannot occur on a three-dimensional common invariant subquotient of W. The native theorem specifies injective and surjective K-linear maps intertwining the E-action on W and all pencil operators, and requires exact equality of the induced matrices in the displayed coordinates. The cubic relation forces the E-action on U to be scalar, contradicting generation of U from the one weight-defect vector. This rules out a specific obstruction in split coordinates only; it does not give a canonical basis for arbitrary codimension two, transfer an arbitrary ambient split into the displayed coordinates, classify all nilpotent pencils or solve Question 5.13.

[Native theorem](../../lean/p036-rank5-squarezero/RankFiveSuttlesOriginal.lean) and [independent import](../../lean/p036-rank5-squarezero/IndependentSuttlesAudit.lean). This later artifact is not asserted by the existing v0.1 manuscript.

## A square-zero ideal of dimension at most three over an algebraically closed field

Let K be an algebraically closed field of characteristic different from two and three. Let V be any finite-dimensional K-vector space with a genuine commutative bilinear multiplication, multiplicative linear weight and a monogenic weight-one generator E; assume principal train rank at most five. Suppose a native submodule S of the weight-zero ideal N has dimension at most three, is E-stable, has S*S=0 and contains N*N. Then there is a Gonshor canonical basis of the original ambient algebra, preserving the chosen E. The native proof constructs a complement of S inside N and transports the full genetic flag back from the split coordinates. This is a condition on the dimension of S, not on the dimension of the whole weight-zero ideal or its codimension; no hypothesis that the ambient is initially split or explicitly coordinated is needed. The native proof uses rank-one common invariant flags, three-dimensional nilpotent-pencil normal form and the regular-pencil exclusion, and joins the flag of S with the generated quotient flag. The eighteen-module closed-field increment did not itself prove transport from an arbitrary non-closed base field; the subsequent five-module result below supplies that extension. Neither proves that every such train algebra admits S or resolves general Question 5.13. The independent earlier codimension-one result after algebraic closure is unchanged.

[Native arbitrary-ambient theorem](../../lean/p036-rank5-squarezero/RankFiveDimThreeOriginal.lean), [closed-field flag construction](../../lean/p036-rank5-squarezero/RankFiveDimThreeGenetic.lean), and [independent import](../../lean/p036-rank5-squarezero/IndependentDimThreeOriginalAudit.lean). This subsequent artifact is separate from the existing v0.1 manuscript.

## Arbitrary-ground-field extension of the dimension-at-most-three theorem

Let K be any field of characteristic different from two and three, and V any finite-dimensional K-vector space with a genuine commutative bilinear multiplication, multiplicative linear weight and a monogenic weight-one generator E; assume principal train rank at most five. Suppose a native submodule S of the weight-zero ideal N has dimension at most three, is E-stable, satisfies S*S=0 and contains N*N. Then the theorem constructs an algebra over L=AlgebraicClosure K of the same ambient dimension and an injective semilinear embedding of V whose image L-spans the extension, preserving multiplication and weight. The extended stable square-zero submodule S' has dimension at most dim S, and the rank, weight-one generation and structural hypotheses persist, giving the actual Gonshor canonical basis with the extended generator E. No infinite-field hypothesis is used: the homogeneous train polynomial has degree at most five while the characteristic exclusion gives cardinality at least five; a homogeneous degree-at-most-cardinality evaluation lemma handles the finite field boundary before coefficient base change. The F5 controls verify the boundary and an actual rank relation transported to its algebraic closure; a nonzero homogeneous degree-six polynomial vanishing at every F5 point confirms why one cannot use unrestricted vanishing there. This establishes the arbitrary-ground-field version of the preceding closed-field square-zero ideal theorem, not the existence of such an S in arbitrary algebras or general Question 5.13. The earlier distinct codimension-one and Suttles obstruction cases are retained unchanged.

[Native field-extension theorem](../../lean/p036-rank5-squarezero/RankFiveFieldOriginal.lean), [finite-field polynomial bridge](../../lean/p036-rank5-squarezero/RankFiveFieldPolynomial.lean), and [independent import and controls](../../lean/p036-rank5-squarezero/IndependentFieldExtensionAudit.lean). This subsequent artifact is separate from the existing v0.1 manuscript.
