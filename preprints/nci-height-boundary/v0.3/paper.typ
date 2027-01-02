#set page(paper: "a4", margin: (x: 27mm, y: 23mm), numbering: "1", header: align(right)[#text(8pt, fill: luma(110))[RESEARCH MANUSCRIPT • VERSION 0.3 • 2 JANUARY 2027]])
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.65em)
#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)")
#set document(title: "The height-four boundary for non-cancelling intersections")
#let theorem(body) = block(width: 100%, inset: 10pt, stroke: 0.6pt + luma(100), fill: luma(247), body)
#align(center)[
  #text(21pt, weight: "bold")[The height-four boundary for\ non-cancelling intersections]
  #v(6pt)
  #text(11pt, style: "italic")[Constructive height-three theorem and a kernel-checked obstruction]
  #v(7pt)
  #text(10pt)[Research manuscript • version 0.3 • 2 January 2027]
]
*Abstract.* The non-cancelling intersections problem asks when a union can be expressed by guarded set operations from its intersections with nonzero inclusion–exclusion coefficients. We prove that every finite bounded poset of height at most three, where height counts strict order edges, has a winning left-linear dot-algebra expression. The construction uses the incidence relation between atoms and coatoms, distinguishing the zero and nonzero bottom-coefficient cases. It gives the corresponding result for any finite nontrivial family of subsets of an arbitrary ambient set. For sharpness we independently formalize a known depth-four counterexample of Wilhelm at the fixed prime 100003, using a finite translation count and a linear residual invariant on Boolean states. Thus the minimum possible height of a counterexample is four, already for the unrestricted expression problem. Both directions are established in Lean 4.35; the height-three original endpoint has additionally passed two external proof checkers.

#text(9pt)[*Keywords:* inclusion–exclusion; finite posets; Möbius inversion; guarded expressions; affine planes; formal verification.]

= Introduction
Möbius inversion translates union measures into alternating sums indexed by intersections @rota. The algebraic identity alone does not provide an expression built from those intersections by disjoint union and contained set difference. Amarilli, Monet and Suciu @ams2024 formulated that additional requirement as the non-cancelling intersections (NCI) conjecture. They also proposed stronger variants, including a left-linear tree restriction. Wilhelm first refuted the left-linear version @wilhelm-linear and then refuted the original unrestricted conjecture @wilhelm-general. His counterexamples have depth four. The general NCI question is therefore not open in the unrestricted sense.

Our purpose is to identify a structural threshold rather than a minimum cardinality. We prove a constructive result at height at most three and independently formalize the known height-four obstruction. The construction of the positive result works even for a finite bounded partial order, without the existence of joins or meets. The direct set-family statement is obtained by a separate verified semantic bridge, not by assuming that an arbitrary poset is an intersection lattice.

#theorem[
  *Theorem 1 (positive side).* Every finite bounded poset of height at most three admits a winning left-linear dot-algebra tree using only its non-top principal ideals of nonzero top-based Möbius coefficient, along with the empty leaf. Consequently, every finite nontrivial set family whose intersection lattice has height at most three admits the prescribed left-linear expression for its union.
]
#theorem[
  *Theorem 2 (sharpness).* There exists a finite nontrivial set family whose intersection lattice has height exactly four and for which no legal dot-algebra tree, even with arbitrary binary branching, expresses the union from non-cancelling proper intersections.
]

The second statement follows mathematically from Wilhelm's published construction, including the same specific prime in Corollary 8.2 @wilhelm-general. We provide an independent Lean formalization with simpler finite-counting and residual arguments. Our height-three proof is recorded in the #link("https://github.com/zycxfyh/math-public/tree/3304957bd323a91fb4012f0e281d0a7072513d7e/lean/nci-height3")[immutable repository commit] dated 28 December 2026, 12:21:57 UTC; manuscript version 0.2 bears that same date. Wilhelm's subsequent version 3, dated 31 December 2026, proves the stronger exact absolute Möbius-occurrence statement in Theorem 36 @wilhelm-v3. Our contribution is the independent native formalization of height-three existence and the sharp height boundary; the exact-occurrence strengthening is outside our proof. The combined mathematical corollary is that four is the minimum counterexample height.

= Definitions and the correspondence to sets <definitions>
Let $P$ be a finite partially ordered set with bottom $0$ and top $1$. Its height is the maximum number of strict edges in a chain. A height-three poset has no chain of five distinct elements. Define $mu(1)=1$ and recursively
$ mu(v)=-sum_(u>v)mu(u) quad (v != 1). $
The recursion determines a unique integer-valued coefficient. A usable principal ideal is $D_v = {u in P: u<=v}$ with $v!=1$ and $mu(v)!=0$. The other allowed leaf is the empty set. At a binary addition node, child sets must be disjoint and the value is their union. At a subtraction node the right child set must be contained in the left, and the value is their difference. A tree is winning if its root is $P$ without $1$. A left-linear tree has a leaf as every right child of an internal node; equivalently it is a legal sequence of guarded moves starting from the empty set.

There is a related toggle presentation. A legal move toggles all vertices below its chosen vertex, only when every one of those vertices currently has the same Boolean value. If all are absent, the move is addition; otherwise it is subtraction. This presentation tracks parity of the number of times a vertex has been toggled. The theorem does not fix the sign of each leaf's occurrence in advance.

For a finite family $cal(F)$, let $U=union_(S in cal(F)) S$. First restrict the ambient type to $U$ so that the empty subfamily intersection is exactly $U$. Let $P$ be the set of distinct subfamily intersections ordered by inclusion. We consider nontrivial families, meaning no member equals $U$. For each $x in U$, there is a smallest intersection $m(x)$ containing it: intersect all family members that contain $x$. The unique smallest node is proper, because $x$ lies in a proper family member. For every intersection $v$,
$ x in v <==> m(x) <= v. $ <pullback>
Thus the map taking a downset $D_v$ to its inverse image under $m$ gives exactly $v$, and the inverse-image map preserves disjoint unions and contained differences. Pulling back a winning poset expression yields the union $U$. This argument is valid for infinite ambient sets because only the list of family members and its intersection nodes must be finite. The Lean implementation constructs that intersection lattice, equality and order reflection, and the point-to-minimum map; no fullness or tightness condition is assumed. In particular, empty intersections are not excluded.

= Constructive proof below height four <lower>
The one-element poset is immediate, using an empty tree. When there is exactly one coatom $c$, every element below the top is at or below $c$, and $mu(c)=-1$; its principal ideal alone wins. This also covers the two-element case. In the remainder there are $m>=2$ coatoms. Every interior element is an atom or coatom: otherwise elements strictly above and below it produce a chain of four edges between the bounds. Classify an element which is both as a coatom, so the two classes are disjoint.

Write $A$ for the non-coatom atoms, and let $d(a)$ be the number of coatoms above $a in A$. This number is positive by finiteness. A degree-one atom is private to one coatom and has coefficient zero. The shared atoms $R={a in A: d(a)>=2}$ have nonzero coefficients. Put $N=|R|$ and $r_c=|R inter D_c|$. Computing the upper coefficients gives
$ mu(c)=-1, quad mu(a)=d(a)-1, quad
mu(0)=m+N-1-sum_c r_c. $ <bottom-identity>
For a shared atom $a$, its usable downset is ${0,a}$. The usable coatom downset consists of its own coatom, the bottom and its incident atoms. Every intermediate construction will use these two kinds of leaves and, when permitted, the bottom leaf.

#figure(table(columns: (1.15fr, 1fr, 1.7fr), inset: 6pt, stroke: 0.45pt + luma(175),
 table.header([Class], [Coefficient], [Usable principal ideal?]),
 [Coatom $c$], [$-1$], [Yes; contains its incident atoms],
 [Private atom $a$], [0], [No; follows its coatom],
 [Shared atom $a$], [$d(a)-1$], [Yes; ${0,a}$],
 [Bottom], [@bottom-identity], [Only if its coefficient is nonzero],
 ), caption: [The two interior levels of a bounded height-three poset and the single obstruction at the bottom.]) <structure>

== Nonzero bottom coefficient
Maintain an occupied state containing the previously selected coatoms and their private atoms, with no shared atoms and no bottom. Add the next coatom's downset. The move is disjoint from the maintained state because this coatom and its private atoms have not been selected. Remove its shared atoms one by one using the permitted two-element downsets ${0,a}$; between two such removals add ${0}$ again. If the coatom has no shared atom, remove just ${0}$. This restores the invariant. Once all coatoms and their private atoms are occupied, add each shared-atom downset and remove the bottom after it. Finally add the bottom itself, arriving at every vertex except the top. All guards are satisfied and all leaves used have nonzero coefficient.

== Zero bottom coefficient
If $N=0$, the identity in @bottom-identity would force $m=1$, already handled. Let $t_c=r_c-1$. Then each $t_c$ is between $-1$ and $N-1$ and their sum is $N-1$. We first choose an order of the coatoms whose prefix sums stay within $[0,N-1]$.

*Prefix lemma.* Given a current sum $q$ in that interval, select a remaining nonnegative term $t$ if $q+t<=N-1$. If no such term fits, then $q>0$: when $q=0$ all nonnegative terms would fit, and a nonempty list of solely negative terms would contradict the remaining total $N-1-q>=0$. If the remaining terms have no $-1$, they are all nonnegative and each exceeds $N-1-q$, again contradicting their total. So a $-1$ exists and preserves the interval. Repeating until all terms are used produces the desired order.

Before each coatom addition maintain the following invariant: the bottom is absent; previous coatoms and precisely their private atoms are present; exactly $q$ shared atoms are present, where $q$ is the current prefix sum. For the next $c$, the prefix condition implies
$ q+r_c-1 <= N-1 quad ==> quad q<=N-r_c. $
Hence the $q$ occupied shared atoms can all fit outside the neighbours of $c$. To achieve this, for each occupied incident atom $a$ choose an unoccupied nonincident atom $a'$. Add ${0,a'}$ and subtract ${0,a}$. The first addition is disjoint because both terms are absent; the second subtraction is contained. This two-move exchange preserves $q$ and clears one incident atom. Such an $a'$ exists whenever an occupied neighbour remains, by the inequality above. After finitely many exchanges the downset of $c$ is disjoint from the occupied state.

Add $D_c$. There are now $q+r_c=q'+1$ occupied shared atoms, where $q'=q+t_c$. The bottom is present. If $c$ is not last, subtract the downset of any one occupied shared atom. This is legal and restores the invariant with $q'$. At the last coatom omit this subtraction. The total prefix sum is $N-1$; thus exactly $N$ shared atoms and the bottom are now present, along with every coatom and private atom. The state is the target.

This proves Theorem 1. Notably, the construction is not a finite census of height-three lattices. Its scheduling argument treats arbitrary finite incidence data, including nonlattices. The proof gives an explicit left-linear sequence in both cases; the formal statement does not claim a running-time bound, a minimal sequence, or the stronger fixed-polarity variant.

= A height-four obstruction <upper>
The lattice construction is inherited from Wilhelm @wilhelm-linear @wilhelm-general. Fix the prime $p=100003$ and the affine plane $X=FF_p^2$. A line $l$ has $p$ points. Each point belongs to $p+1$ lines, and two distinct points determine exactly one line. For each line choose a marked set $M_l$ of 449 points and exactly $p-1$ distinct pairs of marked points. Such a pair collection exists since $binom(449,2)=100576>=100002=p-1$. It need not use every marked point for the argument below.

Consider the following finite supports in reverse inclusion order: the empty set (top), singleton points (coatoms), the selected pairs, all affine lines, and the whole plane (bottom). Distinct lines intersect in at most one point. The support closure contains every intersection of selected supports, and is generated by the singleton point elements as meets in the reverse order. The five types give at most four strict edges in any chain; selecting a point in a selected pair on a line gives a chain of exactly four edges from the plane to the empty support. The abstract support lattice is realized by the finite family of principal downsets of coatoms on the universe of all non-top nodes. Every node is a subfamily intersection and every subfamily intersection is a node, both directions established by the original-family bridge.

At point vertices $A_q$ the coefficient is $-1$; at selected pair vertices $C_e$ it is $1$. For a line vertex $B_l$, the strict ancestors consist of the top, $p$ point vertices and $p-1$ pair vertices. Therefore $mu(B_l)=-(1-p+(p-1))=0$. The line itself cannot be used as a leaf. This is Wilhelm's blocking construction; the new proof below changes the certificate strategy, not the identity of the known mathematical counterexample.

== Linear residual on all evaluated states
Given any legal state $s$ in the lattice, let $b_(s) (v)$ be its indicator (an integer 0 or 1). For a fixed line $l$ and its selected pair collection $E_l$ define
$ R_(l) (s) = b_(s) (B_l)-sum_(q in l)b_(s) (A_q) 
 -sum_(e in E_l)(b_(s) (C_e)-sum_(q in e)b_(s) (A_q)). $ <residual>
Every legal principal leaf has residual zero. For a point leaf on $l$, the line bit and the singleton point contribution cancel, and the pair contributions cancel endpoint contributions; for a selected pair on $l$, the line and pair bits cancel. Other lines and the bottom leaf contribute zero by the support geometry. The line leaf is forbidden by its zero coefficient and the top is not usable. The empty leaf has residual zero as well.

For disjoint sets the indicator of the union is their sum. For a contained difference it is their difference. Therefore $R_l$ adds or subtracts at every guarded internal node. Induction on the actual evaluator proves $R_(l) (s)=0$ at every node of any legal binary tree. This is a direct residual form of the blocking invariant, avoiding explicit construction of a separate net-multiplicity vector at each node.

Project $s$ to its selected point vertices, giving $T_s subset.eq X$. If $T_s inter M_l$ is empty, both endpoint contributions of every pair in $E_l$ vanish. In the residual equation, $b_(s) (B_l)$ is at most one and the pair bits are nonnegative, so $|T_s inter l|<=1$. Equivalently, every line carrying two or more selected points contains a marked selected point. Call such a point set admissible. The projection of any legal state is admissible. This implication uses the actual bit representation and operation guards; it does not depend on left-linearity.

= Finite counting of forbidden sizes <counting>
We now show that the marks can be chosen so that there is no admissible point set $T$ with $2p<=|T|<=4p$. Wilhelm's Lemma 7.2 already proves this using uniformly random marked subsets and real-valued estimates @wilhelm-general. Our proof specializes to $p=100003$ and replaces that sampling model with translations of a fixed finite base set and exact integer bounds. It does not execute a search across the $p^2$ points or construct the astronomical marking array.

Let $t=|T|$ and $j_l=|l inter T|$. The standard first and second incidence moments, also used by Wilhelm, are
$ sum_l j_l=t(p+1), quad sum_l j_l^2=t(t+p). $ <moments>
The first counts labelled incidences; the second counts ordered pairs on each line (equal pairs appear $p+1$ times, unequal pairs once). Call a line short when $2<=j_l<=47$, and write $S$ for the number of short lines. The elementary pointwise integer inequality
$ 48j <= 48 + 2256 [2<=j<=47] + j^2 $
works for $j<=1$, $2<=j<=47$, and $j>=48$ separately. Summing it over all $p(p+1)$ affine lines, then using @moments and $2p<=t<=4p$, gives
$ 96p(p+1) <= 48p(p+1)+2256S+20p^2. $
In particular $2256S>=28p^2+48p$. At the chosen prime this implies $S>=100p$. This estimate is weaker than Wilhelm's quadratic lower bound with constant $1/12$, but enough and convenient for a direct integer proof.

Choose any base set $B subset.eq FF_p$ of cardinal 449. Parameterize each line bijectively by the field and choose an independent translation $s_l in FF_p$. Mark the image of $B+s_l$. For each point on a line there are exactly 449 translations that mark it. If the line is short, the number of translations which hit its trace in $T$ is at most $47 times 449$, and
$ 4 times 47 times 449=84412 <100003=p. $
The full translation space is $M=FF_p^cal(L)$, with one coordinate per affine line. A fixed medium-size set can be admissible only in translation choices that hit all its short traces. Multiplying the per-coordinate cardinal bounds proves
$ 4^E |M_T| <= |M|, quad E=100p, $
where $M_T$ denotes choices admitting $T$. This is a finite product identity plus inequalities, not an appeal to unformalized independence or a random simulation.

There are at most $(K+1)(p^2)^K$ subsets of $X$ of size at most $K=4p$. With $K+1<=2^19$ and $p^2<=2^34$, the count is at most $2^(19+34K)$. Since $19+34K<2E$, it is strictly less than $4^E$. If each translation were bad for some medium-size set, the sum of the cardinalities of their bad-marking sets would cover $M$. But the total is strictly below $|M|$, by multiplying the preceding two bounds. Therefore a translation marking exists for which no admissible $T$ has size in $[2p,4p]$. The Lean proof uses finite-set and finite-function cardinalities, exact integer exponents, and finite unions, not evaluated lists of the entire search domain.

#figure(table(columns: (1.15fr, 1fr, 1.3fr), inset: 5pt, stroke: 0.45pt + luma(175),
 table.header([Quantity], [Value], [Role]),
 [$p$], [100,003], [Prime field],
 [$|B|$], [449], [Translated marks per line],
 [$|E_l|$], [100,002], [Selected pair count],
 [$E$], [10,000,300], [Sufficient short traces],
 [$K$], [400,012], [Largest forbidden size],
 [$19+34K$], [13,600,427], [Upper exponent for candidates],
 [$2E$], [20,000,600], [Strict scale exponent],
 ), caption: [Fixed integer parameters of the formalized marking obstruction. The prime is the same as Wilhelm's Corollary 8.2.])

= No legal binary tree can win <tree>
Each usable principal leaf projects to at most one point. Let $H=2p$. The projection at every valid node has cardinality below $H$: induct on its expression. At a subtraction node, the projected state is a subset of its left child's projection, so the bound is inherited. At addition, the two projected children are disjoint and each contains at most $H-1$ points. Their union therefore has at most $2H-2$ points. If its size reaches $H$, it is a medium-size admissible set forbidden by the chosen marking, a contradiction. The empty leaf also satisfies the bound. This induction proves the assertion for any binary expression tree, unlike a restriction to sequential toggles.

At a winning root the projection would be all $p^2$ points, which exceeds $H-1$. Thus no winning tree exists. The family presentation maps each actual guarded set expression back to a legal lattice expression, so the counterexample holds for real sets, not merely the reflected poset evaluator. The construction and the upper-bound argument prove Theorem 2 for this fixed prime. Combined with the constructive lower bound of Section 3, height four is sharp for both general and left-linear NCI counterexamples.

= Related work and contribution boundaries <prior>
The earlier sign-constrained toggle formulation has a positive crown-free or dismantlable lattice case in Monet's 2020 discussion @monet, drawing on Kelly and Rival @kelly-rival. This overlaps with but does not give the present height-three theorem: for example the rank-three Boolean lattice contains an alternating crown between its atoms and coatoms. Zero-free cases and the Boolean result avoiding one cancelling principal ideal in @ams2024 likewise do not assert this general permitted-leaf left-linear construction. A related Formal Papers atlas source pointer is @deepmind-formal; it concerns a related formalization of the original paper. The Boolean special case and the theorem for arbitrary bounded height-three posets must not be conflated.

The independent finite census reported by Arévalo @arevalo concerns lattices with at most 15 vertices and gives a numerical lower bound on a counterexample's order. That census is not a theorem for arbitrarily large height-three posets, and we do not claim to reproduce it or improve its reported numerical bound. Wilhelm's 2026 general refutation already uses a depth-four lattice and gives the same prime in its corollary. His later v2 discussion credits independent related work of Alexander Walz. We independently formalize Wilhelm's height-four construction using finite counting and residual arguments. This closes the other endpoint of the sharp height boundary in the same original semantics; our height-three proof establishes existence, while Wilhelm's subsequent version gives the stronger exact occurrence result.

= Formal statements and evidence <artifact>
Both sides share Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Height three uses core Lean only. Height four reuses the exact height-three interface, and its finite-field and finite-cardinality lemmas use Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Exact source manifests and local archive pointers are in `ARTIFACT.md`.

#figure(table(columns: (1fr, 1.6fr), inset: 5pt, stroke: 0.45pt + luma(175),
 table.header([Scope], [Qualified theorem / source]),
 [Arbitrary finite bounded poset], [`abstractHeight3Original`\ `Height3RawFamily.lean`],
 [Original family of arbitrary ambient predicates], [`height3AmbientFamily`\ `Height3RawSubfamilies.lean`],
 [Exact primitive toggle/tree semantics], [`height3OriginalDaAndToggle`\ `Height3OriginalInterface.lean`],
 [Existential medium-size marking obstruction], [`actual_marking_exists`\ `Height4IncidenceMomentsDraft.lean`],
 [Actual family, exact height 4, no arbitrary binary tree], [`height_four_counterexample`\ `Height4SharpDraft.lean`],
 ), caption: [Mapping of the main mathematical claims to actual qualified source declarations. Full namespaces and immutable file hashes are in the artifact map.]) <claims>

The height-three qualification checked 17 Lean sources and 242 named declarations, with its two original endpoints also accepted by Nanoda and con-ron. Height four qualified 11 modules and an independent import with 20 axiom reports. The formal development proves the actual family presentation, exact strict height, unique Möbius coefficients, and nonexistence of a winning arbitrary binary expression. Source hashes and the detailed verification/replay evidence for the two endpoints are in `ARTIFACT.md`.

If readers know of related prior work or equivalent results that we may have overlooked, we welcome correspondence.

#bibliography("references.bib", style: "ieee", title: "References")
