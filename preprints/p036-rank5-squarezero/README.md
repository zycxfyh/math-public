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
