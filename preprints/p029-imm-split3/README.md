# Faithful image multiplication modules over a split ring with three-dimensional radical

Let $k$ be any field and $H=k^3$. Fix the ring $R=k\ltimes H$ with
$(a,h)(b,x)=(ab,ax+bh)$. An $R$-module $M$ is image multiplication
(IMM) if for every $R$-linear endomorphism $f$ there is an ideal $I$ of $R$
such that $\operatorname{im}(f)=IM$.

**Classification.** Every finitely generated faithful IMM module over $R$
is isomorphic to exactly one member of the catalogue below. Isomorphisms
are $R$-linear. In particular, each element of the radical keeps its label.
Write $u=\dim_k(M/HM)$ and $w=\dim_k(HM)$. A plane is a two-dimensional
linear subspace of $H$. The last column assumes that $k$ is finite of
order $q$ and uses $L=q^2+q+1$.

| $(u,w)$ | Family | Parameter | Classes over a finite field |
|---|---|---|---:|
| $(1,3)$ | Regular module | One point | $1$ |
| $(2,2)$ | Upper triangular | Ordered pair of distinct planes | $L(L-1)$ |
| $(2,2)$ | Trace zero | Proportionality class of a pullback of $-a^2-bc$ by a linear automorphism of $H$ | $q^2(q^3-1)$ |
| $(3,2)$ | Dependent | A plane | $L$ |
| $(3,2)$ | Independent | Unordered basis of $H$, only over the two-element field | $28$ if $q=2$, otherwise $0$ |
| $(3,1)$ | Linear dual of the regular module | One point | $1$ |

The total number over a finite field is

$$
2+(q^2+q+1)(q^3+q+1)+28\,\mathbf{1}_{q=2}.
$$

The totals for $q=2,3,4$ are **107, 405 and 1,451**. The exception depends
on field size. In particular the four-element field has characteristic two
and contributes no additional classes.

## How the parameters arise

Choose a vector space splitting $M=U\oplus W$ with $W=HM$. The radical
acts by an injective map $\rho:H\to\operatorname{Hom}_k(U,W)$, called
a marking. Faithfulness gives injectivity. Two markings of the same size
give isomorphic modules precisely when there are invertible matrices $P,Q$
with $Q\rho(h)=\rho'(h)P$ for all $h$. The same $P,Q$ must work for
every label $h$.

The image space $T=\rho(H)$ has zero common kernel, and every line in $W$
is the image of an element of $T$. These conditions characterize the IMM
property here. For necessity one can test endomorphisms supported on a
single block. Maps from $U$ to $W$ force coverage of lines. A nonzero map
from $U$ to a line in the common kernel would give a proper endomorphism
image outside $W$. For sufficiency every endomorphism preserves $W$, and
its action there preserves every line, hence is scalar. The common kernel
condition forces the same scalar on the top. A nonzero scalar gives an
automorphism. For scalar zero the image lies in $W$, where a basis of the
image and line coverage supply an ideal realizing it.

The dimension argument and normal forms in the original proof reduce the
middle cases to the following four families.

### Upper triangular matrices

In coordinates $(a,b,c)$ on the marked space, the matrix is
$\left(\begin{smallmatrix}a&b\\0&c\end{smallmatrix}\right)$.
Pull back the planes $a=0$ and $c=0$ in this order. The first has a common
kernel line, the second a common image line. The stabilizer preserves both.
Conversely any change of coordinates preserving the pair has the form

$$
(a,b,c)\longmapsto(\alpha a,\delta a+\beta b+\epsilon c,\gamma c)
\qquad(\alpha\beta\gamma\ne0).
$$

It is realized by $P=\left(\begin{smallmatrix}\beta&-\delta\\0&\alpha\end{smallmatrix}\right)$
and $Q=\left(\begin{smallmatrix}\alpha\beta&\alpha\epsilon\\0&\alpha\gamma\end{smallmatrix}\right)$.
Two independent linear equations, completed to coordinates on $H$, realize
every ordered pair of distinct planes.

### Trace-zero matrices

For $X=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)$ use
the full function $h\mapsto\det(\rho(h))$ up to a common nonzero factor.
The invariant is determined by the marking. To see completeness, let a
linear change of these coordinates multiply the determinant by $r\ne0$.
Write $D,A,B$ for the images of the diagonal, upper and lower standard
generators in that order. Applying $X^2=-\det(X)I$ to the generators and
their pairwise sums gives

$$
A^2=B^2=0,\quad D^2=AB+BA=rI,\quad DA+AD=DB+BD=0.
$$

Choose $v\ne0$ in the image of $B$ and put $u=Av$. Then $Bu=rv$ and
$Bv=0$, so $u,v$ form a basis. The line $kv=\ker B$ is stable under $D$.
Write $Dv=-dv$. It follows that $Du=du$ and $d^2=r$. Taking $P$ with
columns $u,dv$ and $Q=dP$ realizes the given change of coordinates.
This argument works in characteristic two.

### The two rectangular families

In the dependent family the matrix is $[x\mid tI_2]$. The inverse image
of $t=0$ is the plane of matrices of rank at most one. A change preserving
that plane has the form $(x,t)\mapsto(Cx+tb,st)$ with $C$ invertible and
$s\ne0$. The block matrix $P=\left(\begin{smallmatrix}s&0\\-b&C\end{smallmatrix}\right)$
and $Q=sC$ realize the change. Every plane occurs.

The independent family has matrices
$\left(\begin{smallmatrix}a&0&c\\0&b&c\end{smallmatrix}\right)$.
Only three lines occur as images of rank-one matrices. These exhaust the
lines of $k^2$ exactly when $k$ has two elements. In that case the three
nonzero rank-one matrices pull back to a basis of $H$. Output basis
changes realize all six permutations, with the corresponding input
permutations forced. Forgetting the order gives the precise parameter.
There are $168/6=28$ such bases.

## Formal verification

The source uses the split square-zero extension of $k$ by $k^3$. The main
classification takes only the original module hypotheses. It derives the
compatible $k$-action and finite dimensionality.

- [Classification, pairwise distinction, acceptance and total](../../lean/p029-imm-split3/FieldCatalog.lean)
- [The explicit parameter bijections](../../lean/p029-imm-split3/FieldGeometry.lean)
  with proofs for [planes](../../lean/p029-imm-split3/FieldPlanes.lean),
  [quadratic forms](../../lean/p029-imm-split3/FieldTrace.lean) and
  [unordered bases](../../lean/p029-imm-split3/FieldUnordered.lean)
- [Orbit counts](../../lean/p029-imm-split3/FieldOrbitCounts.lean) and
  [exhaustion of the middle cases](../../lean/p029-imm-split3/FieldMiddle.lean)
- [Independent consumer](../../lean/p029-imm-split3/FieldAudit.lean) stating
  the image condition with ideals and proving that every complete,
  irredundant family of valid representatives has the stated cardinality
- [Replay and source manifests](../../lean/p029-imm-split3/README.md)

## Scope and prior work

Violeta Leoreanu-Fotea and Erisa Cumpăratu,
[Image Multiplication Modules over Commutative Rings](https://arxiv.org/html/2612.40528v1#S9),
arXiv:2612.40528v1, Section 6 and Problem 9.1, give the split
dimension pairs and ask for the isomorphism classes. This result addresses
the split case in radical dimension three. Nonsplit rings, larger radical
dimensions and equivalence allowing ring automorphisms lie outside the
statement. No priority claim is made.

The [arbitrary-field version 0.2](v0.2/VERSION.md), [ten-page PDF](v0.2/paper.pdf), [AMS LaTeX](v0.2/paper.tex), and [artifact notes](v0.2/ARTIFACT.md) present the completed fixed-ring classification above. The earlier binary edition remains unchanged.

See the [research contribution statement](../../README.md#contributions).

The [original binary proof](../../lean/p029-imm-split3/SplitThreeOriginalFinal.lean)
and its technical preprint remain available. At $q=2$ the middle two
counts split as $42+28$ and $7+28$.

[Binary version 0.1, 28 December 2026](v0.1/VERSION.md) ·
[six-page PDF](v0.1/paper.pdf) · [AMS LaTeX](v0.1/paper.tex) ·
[alternate Typst](v0.1/paper.typ) · [references](v0.1/references.bib).
