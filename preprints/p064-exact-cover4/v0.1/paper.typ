#set page(paper:"a4",margin:(x:24mm,y:23mm),numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.")
#align(center)[#text(size:19pt,weight:"bold")[Exact hyperplane covers of the real four-cube: a certified extremizer classification]

#text(size:9pt)[29 December 2026 · Version 0.1]]
*Abstract.* We give a complete native proof certificate for the extremizer classification of exact affine-hyperplane covers of subsets of the real four-dimensional Boolean cube. Four hyperplanes always suffice, and four are necessary exactly when the target is the entire cube minus one vertex. The upper certificates contain genuine integer-coefficient hyperplanes for all 65,536 targets; they are checked against the original real semantics. The lower bound is the four-dimensional special case of the Alon–Füredi missing-singleton theorem, proved by the alternating sum of a product of at most three affine forms. The finite classification and both directions of the real-semantic bridge are verified in Lean. No enumeration of all real plane intersections is required.

*Keywords:* hypercube, affine hyperplanes, exact cover, finite differences, formal verification.

= Exact covers and prior work
<exact-covers-and-prior-work>
Let $C_n = { 0\,1 }^n subset.eq bb(R)^n$. An affine hyperplane is
specified by a normal $a in bb(R)^n without { 0 }$ and a scalar
$b in bb(R)$ through the equation $a dot.op x = b$. For
$S subset.eq C_n$, define $"ec"\(S\)$ as the minimum size of a family
$cal(H)$ of genuine affine hyperplanes with
$ C_n inter union.big_(H in cal(H)) H = S\,#h(2em) "ec"\(n\)= max_(S subset.eq C_n) "ec"\(S\). $
The planes may overlap on the target and are not required to form a
partition. The empty family covers the empty target. The full cube is
covered by two coordinate hyperplanes, for example $x_1 = 0$ and
$x_1 = 1$.

Alon and Füredi @alon showed that omitting exactly one vertex requires
$n$ hyperplanes, hence $"ec"\(n\)gt.eq n$. Aaronson, Groenland, Grzesik,
Johnston and Kielak @aaronson, Theorem 1, found exact cover numbers when
two, three or four vertices are omitted, giving at most $n - 1$
hyperplanes in those cases. Their proof for four omitted vertices uses
computational checks for dimensions at most seven. Recently Johnston
@johnston, Theorem 3 and Corollary 4, determined the asymptotic order
$"ec"\(n\)= Theta\(2^n\/n^2\)$. Problem 5 asks whether an asymptotic
leading constant exists and whether it equals one.

Here we focus on the finite four-dimensional instance. Our aim is a
single machine-checked certificate for the complete extremizer
classification over all subsets of the actual real cube. The
missing-singleton lower argument and the preceding few-omissions cases
are explicitly prior results.

#block[
#strong[Theorem 1]. #emph[For every subset $S subset.eq C_4$,
$ "ec"\(S\)lt.eq 4\,#h(2em) "ec"\(S\)= 4 med arrow.l.r.double med S = C_4 without { v } quad upright("for some ") v in C_4 . $
Consequently $"ec"\(4\)= 4$. Exactly 16 targets among the $65\,536$
subsets of $C_4$ attain this maximum, and the other $65\,520$ admit at
most three hyperplanes.]

]
The count is an elementary consequence of the classification and the 16
cube vertices. It is not a separate table of all possible exact-cover
minima.

= A finite sufficient family of integer hyperplanes
<a-finite-sufficient-family-of-integer-hyperplanes>
Index the 16 vertices by $v = 0\,dots.h\,15$, using the four binary
digits of $v$ as the coordinates of the vertex $x_v$. For a target $S$,
encode its membership by the nonnegative integer
$ M\(S\)= sum_(x_v in S) 2^v . $ Every target has a unique mask in
$\[0\,2^16\)$, by the bijection between the actual vertices and binary
words of length four. For a genuine hyperplane $H$, its mask is
$ B\(H\)= sum_(0 lt.eq v < 16\
x_v in H) 2^v . $ The mask of the union restricted to the cube is the
bitwise OR of the constituent masks, not their arithmetic sum unless the
masks are disjoint. Exact cover is therefore equivalent to the equality
of this OR to $M\(S\)$. The omitted-singleton masks are exactly
$ { 65535 - 2^v : 0 lt.eq v < 16 } . $

The construction chooses a table of 536 candidate intersection masks
with explicit integer coefficient witnesses $\(a_1\,a_2\,a_3\,a_4\,b\)$,
taking the normal in ${ - 3\,- 2\,dots.h\,3 }^4 without { 0 }$. For each
normal, values $a dot.op x_v$ on the cube determine the possible
right-hand sides and the associated nonempty masks. Duplicate masks may
be collapsed while retaining a representative normal. Small integer
normals are sufficient for the witnesses here; we do not assert that
these patterns exhaust the intersections of all real hyperplanes.

A simple discovery procedure constructs witness lists. For each nonzero
target mask $M$, let $j$ be its lowest set bit. Among table masks
$P subset.eq M$ containing bit $j$, choose one and recurse on
$M without P$. In numeric mask coding this has smaller mask value, so
one may compute the witness length by
$ D\(0\)= 0\,#h(2em) D\(M\)= 1 + min_(P subset.eq M\
j in P) D\(M without P\)\, $ where the minimum refers only to the
candidate patterns and the chosen disjoint-cover recurrence. Singleton
patterns ensure the recursion is defined. This produces a sufficient
family of witness lists. It is not used to prove that the resulting
disjoint covers are minimum among all overlapping covers.

= Verifying all upper certificates
<verifying-all-upper-certificates>
The proof uses finite certificate checking rather than trusting the
discovery procedure. There are two independent obligations for the
finite data.

First, each table entry consists of a mask and its actual plane
coefficients. The checker verifies that at least one normal coefficient
is nonzero, and determines the plane's intersection by evaluating its
affine equation at all 16 binary vertices. It requires equality with the
stored mask. A balanced binary table supplies lookup; an induction on
this table establishes the implication from a successful lookup and
table validity to a genuine plane with precisely that mask. An absent
lookup contributes zero mask and is filtered out, so it cannot introduce
a spurious covering element or increase the size bound.

Second, for each target mask $M$ the checker is given a list of table
identifiers. It checks the exact bitwise OR and the size bound
$ \|upright(l i s t)\|lt.eq cases(delim: "{", 4\, & M = 65535 - 2^v med upright("for some ") 0 lt.eq v < 16\,, 3\, & upright("otherwise") .) $
The soundness lemma constructs actual plane witnesses from valid table
entries and transfers the bitwise union property to membership of every
vertex. The proof need not trust how a row was found, guarantee the
discovery procedure's optimality, or establish completeness of the plane
table for arbitrary real intersections.

The universal quantifier is covered by 256 consecutive intervals of
length 256, grouped into 16 larger intervals of length 4096. Each
interval checks all witness rows in its domain, and the
range-combination lemma joins adjacent intervals. The short interval
already compiled during proof qualification is reused once within the
final group. The resulting theorem covers precisely $\[0\,65536\)$:
every mask appears, including zero and the full mask. This is a finite
exhaustive certificate, not a sampled test. It follows that all targets
apart from the omitted-singleton family admit at most three genuine
hyperplanes, while every target admits at most four.

The passage to real coordinates uses ordinary coercion of integers to
reals for the upper witnesses, preserving both nonzero normals and each
affine equation. The bridge also expresses arbitrary real planes and
exact cover existence in indexed form and back, by the proved bijection
between the 16 labels and the actual cube. Thus the upper result has the
claimed mathematical interpretation.

= The real-coefficient lower bound
<the-real-coefficient-lower-bound>
We include the special four-dimensional Alon--Füredi argument @alon, for
arbitrary real coefficients. Let $v in C_4$, and suppose at most three
genuine real affine hyperplanes exactly cover $C_4 without { v }$.
Choose linear-affine forms $L_i\(x\)= a_i dot.op x - b_i$ whose zeros
give the planes. If there are fewer than three factors, pad the product
by constant one factors, not by additional genuine planes.

The polynomial $F\(x\)= product_(i = 1)^3 L_i\(x\)$ has total degree at
most three. For any polynomial of total degree at most three in four
variables, $ sum_(x in C_4)\(- 1\)^(x_1 + x_2 + x_3 + x_4) F\(x\)= 0 . $
Indeed, every monomial involves at most three distinct coordinates. For
a coordinate absent from that monomial, the two terms in the sum with
that bit equal to zero and one have the same monomial value and opposite
signs. Linearity gives the stated identity.

But the exact cover property implies $F\(x\)= 0$ for every cube vertex
$x eq.not v$, whereas $F\(v\)eq.not 0$ because none of the actual planes
contains $v$. The alternating sum then equals
$plus.minus F\(v\)eq.not 0$, a contradiction. This excludes every cover
by at most three arbitrary real affine hyperplanes. In this case four
suffice by the explicit construction $x_i = 1 - v_i$ for
$i = 1\,2\,3\,4$, since every other vertex differs from $v$ in at least
one coordinate.

Combining this lower bound with the universal checked upper certificates
gives both directions of the classification. The complement of a
singleton has 15 vertices and there are exactly 16 distinct such
targets; for every other subset the certificate gives at most three
hyperplanes.

= Formal proof and reproducibility
<formal-proof-and-reproducibility>
The formal object `OriginalExactCover` uses actual vectors
$upright(F i n)\(4\)arrow.r bb(R)$, nonzero real normals, original
affine incidence and a list of valid planes with the required
cardinality bound. Duplicate list entries, if present, cannot improve a
cardinality bound; they can be removed. The theorem
`cover_semantic_equivalence` maps this definition to indexed exact
covers in both directions. Thus arbitrary real hyperplanes are admitted
in the lower theorem, not restricted to integer normals.

The 26-module proof includes the integer witness table and exact
membership checker, the range-joining certificates, the real bridge and
the alternating sum. The main native declarations in namespace
`CubeCover4` are

- `actualTable_good`, `check_sound`, `range_sound`, `all_masks`\;

- `cover3_except_missing_singleton`, `no_short_real_cover`\;

- `cover_semantic_equivalence`\;

- `original_ec4_exact`, `original_needs_four_iff`.

The final native audit reports 44 named axiom results using only
standard axioms or a subset. Explicit controls cover an empty target,
valid singleton, invalid zero normal, missing union, wrong target and
the rejected short cover for an omitted singleton. The proof uses pinned
Lean 4.38.0-rc2 and Mathlib; the exact source and reproducible
instructions accompany this manuscript.

This finite all-target classification is a certified small-dimensional
result, distinct from the asymptotic question raised by Johnston
@johnston. The classical lower bound and prior few-omission results are
not presented as new discoveries.

#bibliography("references.bib",style:"ieee",title:"References")
