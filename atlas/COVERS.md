# When two hyperplanes do the work of three

[Proof Atlas](README.md) · [Research note and previous work](../preprints/p064-exact-cover4/README.md) · [Formal extremal theorem](../lean/p064-exact-cover4/OriginalCover4.lean)

This is a **supplemental computation** for the four-cube experiment. The
Lean theorem classifies the targets requiring four hyperplanes. The
minimum counts and multiplicities below come from two separate finite
calculations. They have no claim of Lean verification or priority.

[Play The Seventh Light](lights/PLAY.md) · [Try the other 17 puzzles](https://zycxfyh.github.io/math-public/lights.html#levels) · [Why the final pair is unique](lights/README.md)

## A seven-vertex example

Label a vertex by the bits of its integer index, with the first coordinate
in the least significant bit. Bit $i$ of a 16-bit mask selects vertex $i$.
Choose **Overlap saves a plane** in the experiment or open
`cube.html?mask=0357&mode=minimum` in the built site.

The seven selected indices are $0,1,2,4,6,8,9$. The [published row](../lean/p064-exact-cover4/Group00.lean#L869)
uses planes 0, 1 and 122. Their vertex sets are disjoint. Consider instead

| Equation | Selected indices | Plane in the [table](../lean/p064-exact-cover4/CoverTable.lean) |
| --- | --- | ---: |
| $x_1+x_4=0$ | 0, 2, 4, 6 | 272 |
| $x_2+x_3=0$ | 0, 1, 8, 9 | 488 |

The planes share vertex 0. Their union on the cube is exactly the desired
set. A single proper hyperplane cannot work because the set contains the
origin and all four coordinate unit vectors. These five vertices are
affinely independent. Thus the minimum here is two.

## Count the vertices in three dimensions

[Rotate the 0357 model on GitHub](figures/cube-0357.stl) ·
[Edit the selection](https://zycxfyh.github.io/math-public/cube.html?mask=0357&mode=minimum&view=3d) ·
[中文版](https://zycxfyh.github.io/math-public/cube.zh.html?mask=0357&mode=minimum&view=3d)

Find the box. It represents vertex 0, the only point shared by the two
traces. Three large beads on the outer cube represent vertices 2, 4
and 6. The other three represent 1, 8 and 9. Count the box only once.
The nine small beads are outside the target. Switch to the stored
certificate to see the box replaced by a large bead.

The rods form the graph of the four-cube. The outer corners have fourth
coordinate 0 and the inner corners have fourth coordinate 1. To obtain
this Schlegel diagram, project from $(1/2,1/2,1/2,-7/9)$ onto the facet
$x_4=0$. On that facet, subtract the center and multiply coordinates by
96. The half-side is 48 for the outer cube. The inner vertices are
scaled by $(7/9)/(1+7/9)=7/16$, giving half-side 21. The projection
preserves adjacency. Evaluate the equations on the original four bits.

The [mesh generator](tests/prepare-solid.mjs) uses Manifold to create
six reusable pieces. Each contains a marker and four half-rods. The
[browser](static/solid.js) places sixteen reflected pieces and reverses
triangle winding for odd reflections. The [tests](tests/solid.test.mjs)
check that the open boundaries match for all marker choices and that
each joint connects vertices differing in one bit. They also read back
binary STL examples and check a single shell of genus $32-16+1=17$.

Use millimetres when importing the STL. Color is available in the web
view. Shape and size carry the selection in the monochrome file.
Inspect the geometry and supports in a slicer before printing. The
checks here cover digital meshes only.

## What is counted

A **trace** is the nonempty set of cube vertices on one affine hyperplane
with nonzero normal. A cover is exact if the union of its traces equals
the target. It may cover a vertex more than once. The disjoint column
forbids repeated coverage at the vertices. Both columns count **targets**.

| Minimum number of hyperplanes | Overlaps allowed | Disjoint traces required |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 536 | 536 |
| 2 | 33,399 | 29,319 |
| 3 | 31,584 | 35,664 |
| 4 | 16 | 16 |
| **All targets** | **65,536** | **65,536** |

In 4,080 cases overlap reduces the minimum from three to two. The
`optimal_trace_families` column of `cube-minima.csv` counts the unordered
families of distinct traces attaining the unrestricted minimum on one
target. Different equations giving the same trace count once. For the
empty target the empty family is the unique optimum.

## Why the list of traces is complete

Lift each vertex $v$ to $(1,v)$ in five dimensions. A proper hyperplane
satisfies a nonzero homogeneous equation on the lifted points, so its
nonempty trace has a basis of at most four lifted points. A cube point
belongs to the trace exactly when its lift lies in their span. Indeed the
span is contained in the hyperplane kernel, and the basis spans every
point of the trace by construction.

The [browser](static/covers.js) enumerates every independent subset of at
most four lifted points, and collects all cube points in its span. It
then checks set equality with the 536 distinct nonempty traces obtained
by evaluating the stored integer equations. This gives both directions
of the check. Every real trace must occur in the span enumeration and
every enumerated set is realized by an actual equation. Simply bounding
the coefficients in a search would leave a gap here.

The [Python audit](cover_census.py) constructs the same list differently.
It takes the signed minors of every four-row matrix of lifted points. A
nonzero cofactor vector gives a rank-four kernel. Intersect all resulting
vertex sets, closing under finite intersections, and discard the empty and
full sets. To see why this covers lower ranks, extend a basis of a trace
to a five-element basis using lifted cube vertices. For each added basis
vector omit it and take the span of the remaining four. The intersection
of these spans is exactly the original span. The lifted origin and unit
vectors guarantee that extensions exist.

## Two ways to count optimal covers

**Browser.** For each vertex set $S$, a subset sum counts the traces
contained in $S$. Call this number $b(S)$. Among those traces, the number
of unordered families of size $k$ with union exactly $S$ is

$$
N_k(S)=\sum_{T\subseteq S}(-1)^{|S|-|T|}\binom{b(T)}{k}.
$$

The first nonzero count gives the minimum. The program uses a subset
zeta transform and Möbius inversion for $k=1,2,3,4$, and separately
enumerates all pairs to find overlapping witnesses. Its fraction-free
rank tests start with entries 0 and 1. Each elimination step sends an
absolute bound $B$ to at most $2B^2$, so four steps stay within 32,768.
The binomial factors are bounded by $\binom{536}{4}$. Intermediate
inversion counts are nonnegative counts with partial coverage constraints,
so the integer calculations fit exactly in JavaScript numbers.

**Python.** Start from the empty set and add one trace at a time. Retain
only strict unions, which increase the mask as an integer. Traverse masks
in that order, recording the shortest distance and the number of shortest
paths. Repeat the distance update with a disjointness condition. A
minimum family has no redundant trace, so every ordering of its $k$
members gives a new shortest path. Divide the path count by $k!$.

## Reproduce the comparison

```sh
python -B -m atlas build
node --test atlas/tests/math.test.mjs
```

The [test](tests/math.test.mjs) compares all 65,536 minima and optimal
family counts with the independently generated CSV. It checks every
original certificate against its Lean source line, verifies each exact
union and compares its length with the disjoint minimum. No Lean compiler
runs in this experiment.

For the underlying exact-cover problem see [Aaronson, Groenland, Grzesik, Johnston and Kielak](https://arxiv.org/abs/2010.00315)
and the [research note's full references](../preprints/p064-exact-cover4/README.md#sources-and-prior-work).
This finite computation makes no asymptotic claim.
