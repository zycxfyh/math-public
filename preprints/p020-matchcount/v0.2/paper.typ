#set page(paper:"a4",margin:(x:24mm,y:23mm), numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.")
#align(center)[#text(size:19pt,weight:"bold")[Exact small matching-count selection depths and rank-two comparison bounds]

#text(size:9pt)[29 December 2026 · Version 0.2]]
*Abstract.* Fix a perfect matching on $2m$ distinct unordered keys and announce the number of matched pairs among the $k$ smallest keys. The exact comparison counts for all initially admissible ranks and announcements on two, four and six keys are determined. At rank two for $m>=2$, announcement one costs $m$, and announcement zero costs $2m+ceil(log_2 m)-2$ for selecting the second or returning the first two in order. Ordinary second-selection costs exactly one more, so the worst-announcement saving is exactly one. For full-pair announcement $r$ at even rank $2r<=m$, we prove $C+1<=A_(2r,r)\(2m\)<=C+r$ where $C$ is ordinary rank-$r$ selection on $m$ representatives. These exact results, bounds and legal-path semantics are verified in Lean.

*Keywords:* deterministic selection, comparison trees, matching count, finite certificates.

= The conditional comparison model
<the-conditional-comparison-model>
Qin and Sun @qin, Section 7.1, consider selection of rank
$1 lt.eq k lt.eq m$ among $2 m$ initially unordered distinct keys
equipped with a fixed perfect matching. Their oracle announces the
integer $r$, the number of pairs whose two endpoints lie among the $k$
smallest keys. All comparisons between keys are allowed, whether or not
the keys are paired. The matching and the announced number are part of
the input, so pair lookup and reading $r$ cost no comparisons.

Let $U_k\(2 m\)$ be the least worst-case number of deterministic
comparisons without an announcement. Write $A_(k\,r)\(2 m\)$ for the
analogous quantity conditional on a specified feasible announcement
$r$\; the worst announced optimum is
$ A_k\(2 m\)= max_(0 lt.eq r lt.eq floor(k/2)) A_(k\,r)\(2 m\). $
The conditional optimization allows a different algorithm for every
announcement. The maximum therefore coincides with the complexity of one
algorithm with the announcement supplied as an input. The cost counts
only comparisons on input orders consistent with the specified
announcement.

Qin and Sun @qin, Conjecture 7.3, ask whether
$ limsup_(m arrow.r oo) max_(1 lt.eq k lt.eq m) frac(U_k\(2 m\)- A_k\(2 m\), 2 m) = 0 . $
Their Proposition 7.4 connects that conjecture to the asymptotic
deterministic median constant. The finite exact table and the rank-two
promises analyzed here address restricted instances of that problem.

= Exact finite table
<exact-finite-table>
#block[
#strong[Theorem 1]. #emph[The following table gives every original rank
and feasible announcement for $2 m in {2,4,6}$:
#table(columns:(auto,auto,auto,auto,auto,auto),align:right,table.header([$2m$],[$k$],[$U_k$],[$A_(k,0)$],[$A_(k,1)$],[$A_k$]),[2],[1],[1],[1],[—],[1],[4],[1],[3],[3],[—],[3],[4],[2],[4],[3],[2],[3],[6],[1],[5],[5],[—],[5],[6],[2],[7],[6],[3],[6],[6],[3],[8],[5],[7],[7])
 A dash denotes an infeasible announcement. Every
number is an exact minimum, not merely the depth of a proposed
strategy.]

]
For $k = 1$, the matching count is always zero, and these entries reduce
to ordinary minimum selection. At the median rank of six keys,
announcement zero gives a depth-five algorithm (the known pair-balance
upper bound), whereas announcement one requires seven comparisons. At
rank two, the latter announcement is substantially easier, requiring
only three comparisons. The worst announcement thus depends on rank; at
these finite sizes the maximal saving after taking the worst feasible
announcement is one comparison.

= Certificate soundness and legal-path costs
<certificate-soundness-and-legal-path-costs>
A comparison state records strict inequalities between labeled keys. A
total order is legal for the state if it respects all recorded
inequalities and, in the announced case, realizes the designated pair
count. A leaf is correct only if every legal order makes its designated
label have target rank.

The lower certificates prove that no comparison tree of a specified
height solves a given state. Each row stores a state, remaining depth,
and two legal orders with different target labels. Thus no leaf at that
state can be correct. At positive depth the certificate also gives a
losing continuation for every possible comparison not already recorded.
A comparison with known outcome can be removed without altering any
correct output. Otherwise an adverse continuation is represented by a
smaller-depth row and an injective relabeling of keys. In the announced
case the relabeling must also preserve the matching, since an arbitrary
permutation of labels need not preserve the pair count. The checker
verifies the recorded comparison outcomes, state implication under
transport, legality of witnesses, and the smaller-depth and
earlier-index requirements.

Induction on remaining depth yields the lower bound: a leaf fails by the
two witnesses, and a nonredundant internal comparison has at least one
legal continuation to a certified failed state. The reference order also
rules out cyclic certificates. The method permits states represented by
redundant constraints, without requiring an external transitive-closure
oracle.

Upper certificates specify explicit comparison trees, checked on every
permutation of the fixed key set. Each legal input must reach a leaf
carrying the correct rank. The verifier checks injective position maps,
the actual matching count, and the target rank at that leaf. Packed
proof data and checker soundness are formalized separately; an external
certificate generator is not trusted for logical correctness. Native
controls reject a mismatched leaf, a missing comparison branch, a cyclic
reference, and a relabeling that fails to preserve the matching.

An ordinary tree of height at most $d$ uses at most $d$ comparisons on
every input. Conversely, suppose a tree is correct on every legal input
and uses at most $d$ comparisons on those inputs, but has arbitrarily
longer branches on illegal ones. Replace all comparisons after depth $d$
by an arbitrary fallback leaf. No legal input reaches a replaced
comparison, since it would exceed the legal-path cost bound. Induction
on the tree verifies that the truncated tree agrees with the original on
every legal input and has height at most $d$. Consequently the finite
height certificates establish optimality for the original legal-path
comparison cost without imposing a restriction on illegal input
behavior.

= Exact rank-two selection with announcement one
<exact-rank-two-selection-with-announcement-one>
Consider $k = 2\,r = 1$. The two smallest keys themselves form a pair;
the announcement does not reveal which pair.

#block[
#strong[Theorem 2]. #emph[For every $m gt.eq 2$,
$ A_(2\,1)\(2 m\)= m . $ The least worst-case comparison count for
returning both smallest keys in increasing order under the same promise
is also $m$.]

]
#block[
#emph[Upper bound.] Choose one representative from each of the $m$
pairs, independently of the unknown order. The pair containing the two
smallest keys has a representative smaller than every representative
from other pairs. Thus $m - 1$ comparisons suffice to find the minimum
representative, which identifies the designated pair. One further
comparison between its endpoints determines the larger of its two keys,
which is precisely the second-smallest key. The smaller key is the
partner of the returned key, so no extra comparison is needed to return
the ordered pair.~◻

]
#block[
#emph[Lower bound.] Label the $m$ pairs as $\(a_i\,b_i\)$ for
$i = 1\,dots.h\,m$ and consider the legal baseline order
$ a_1 < b_1 < a_2 < b_2 < dots.h.c < a_m < b_m . $ Any correct
deterministic tree must return $b_1$ on this order. Let its sequence of
queries on the baseline input be the trace.

For every $j > 1$, move the entire pair $\(a_j\,b_j\)$ to the beginning
of the baseline order, preserving their internal order and the relative
order of all other keys. This is another legal input with
second-smallest key $b_j$. Therefore some comparison along the baseline
trace must change its answer: otherwise both orders would follow that
trace to the same leaf. The only answers that change are comparisons
between an endpoint of pair $j$ and a key from an earlier pair. In the
original order each such comparison is lost by pair $j$. A cross-pair
comparison has just one losing pair on the baseline order, and can
therefore distinguish this move for at most one index $j$. All $m - 1$
other pair moves must be distinguished, requiring at least $m - 1$
cross-pair comparisons.

Finally swap the two first-pair keys, leaving every other position
unchanged. This legal order changes the second-smallest key from $b_1$
to $a_1$. The only query whose answer changes is the comparison of these
two keys. The baseline trace must contain such a query, different from
the cross-pair comparisons already counted. Thus it has at least $m$
comparisons. Since the baseline order is legal, this is a lower bound on
the original worst legal-path cost.

Returning the ordered top two cannot cost fewer comparisons than
returning the second-smallest alone: discard the first output. The upper
bound already achieves both outputs with $m$ comparisons.~◻

]
The Lean theorem includes the natural boundary $m = 1$ with one
comparison, although $k = 2 > m$ is outside the original problem domain.
Its native consistency theorems also recover $A_(2\,1)\(4\)= 2$ and
$A_(2\,1)\(6\)= 3$ from the finite table.

= Exact rank-two selection with announcement zero
<exact-rank-two-selection-with-announcement-zero>
When $k = 2\,r = 0$, the two smallest keys belong to different matched
pairs. Let $d$ be the least nonnegative integer such that $m lt.eq 2^d$.

#block[
#strong[Theorem 3]. #emph[For every $m gt.eq 2$,
$ A_(2\,0)\(2 m\)= 2 m + d - 2\,#h(2em) d = ceil(log_2 m) . $
The same exact cost holds for returning the two smallest keys in
increasing order. Both outputs have separately verified upper and lower
bounds in the original worst legal-path comparison model.]

]
#block[
#emph[Lower bound.] Write $n = 2 m$ and
$L = d + 1 = ceil(log_2 n)$. An adversary maintains the directed
graph of strict comparison answers, with edges directed from smaller to
larger keys. A vertex is undefeated if no answer edge enters it. The
first-defeat forest partitions all vertices into rooted components whose
roots are exactly the undefeated vertices. Initially each component is a
singleton.

When two distinct undefeated vertices are compared, declare the root of
the larger component smaller (break ties arbitrarily) and merge the
components by an edge from winner to loser. When only one endpoint is
undefeated, declare it smaller. When both endpoints are defeated, use
any total order extending the existing answers. An identical-label query
is false and records no strict edge. These rules preserve acyclicity: no
directed path can enter an undefeated vertex, and comparisons between
defeated vertices respect the chosen extension. They also preserve the
first-defeat partition. In particular each nonroot loses for the first
time in a root-versus-root comparison, and a root gains a new direct
forest child precisely when it wins such a comparison.

If an undefeated root has $h$ direct children and weight $w$ (the
cardinality of its component), then $w lt.eq 2^h$: its weight starts at
one and at most doubles on each such win. At any prefix of $C$
comparisons, let $R$ be the number of undefeated roots and $E$ the
number of comparisons other than first defeats. Thus $ C = n - R + E . $
Call a direct child of a current root clean if no comparison answer
enters it from a vertex other than that root. Its first incoming answer
is from the root; any later answer that spoils cleanliness is an extra
comparison, and each extra comparison spoils at most one child. Across
all current roots at most $E$ direct children are not clean.

We show that if $C < n + L - 3$, two legal total orders extend the
transcript and have distinct second elements.

If two undefeated roots belong to different matched pairs, put those two
roots first in either order and extend the remaining acyclic relation to
a total order. Both completions realize $r = 0$. This includes every
case $R gt.eq 3$, because a pair contains only two vertices.

Suppose $R = 1$, with root $u$. Its component has weight $n$, so it has
at least $L$ direct children. At most one is the matching partner of
$u$\; at most $E$ are not clean. The prefix inequality and
$C = n - 1 + E$ imply $E lt.eq L - 3$. Hence at least two clean children
are not the mate of $u$. For any such child $v$, put $u$ first and $v$
second; these vertices have no other predecessors and their pair labels
differ. A topological extension provides the remaining order. Distinct
children give distinct second elements.

The remaining possibility is $R = 2$ with the roots $u\,v$ themselves
matched. Let their respective component weights be $a\,b$ and
direct-child counts $h_u\,h_v$. The forest partition gives $a + b = n$,
and $ n - 1 lt.eq a b lt.eq 2^(h_u + h_v) . $ The first inequality
follows from $\(a - 1\)\(b - 1\)gt.eq 0$. Since $n gt.eq 4$ is even,
$n - 1$ is odd and exceeds one; it cannot equal a power of two.
Consequently $2^(h_u + h_v) gt.eq n$ and $h_u + h_v gt.eq L$. All
children of these two roots are defeated vertices, so no child is its
own root's mate. Since $C = n - 2 + E$, the short-prefix hypothesis
implies $E lt.eq L - 2$. At least two distinct clean children remain
across the roots. For each, put its own root first and that child
second, then extend the remaining relation. Both completions realize the
announced count and have different second labels.

An undefeated root always exists in the finite acyclic answer graph.
This exhausts the cases. A correct tree cannot terminate at a short
prefix, since the two legal completions require different outputs.
Follow the adversary to a prefix of length $n + L - 4$. A legal
completion exists at that prefix and necessarily incurs at least one
further comparison. This yields a lower bound of
$n + L - 3 = 2 m + d - 2$ on a legal input. The argument does not
require the adversary's arbitrary answers beyond this threshold to
remain promise-compatible. Projecting the second output gives the same
lower bound for ordered top-two selection.~◻

]
#block[
#emph[Upper bound.] Compare the two endpoints of each matched pair,
obtaining $m$ pair minima. Under announcement zero the two smallest keys
of the whole input occur among these minima. This reduction is already
implicit in Qin and Sun @qin, Proposition 7.4.

Use a balanced knockout tournament on the $m$ minima with capacity
$2^d$\; unused bracket positions are byes, not comparable sentinels.
There are $m - 1$ real matches. The champion wins at most $d$ of them
directly, and the second smallest key must have lost directly to the
champion: otherwise its winner would be a third key smaller than it.
Scan the champion's list of direct losers to find its smallest member,
using at most $d - 1$ comparisons; the list is nonempty since
$m gt.eq 2$. The entire cost is at most
$ m +\(m - 1\)+\(d - 1\)= 2 m + d - 2 . $ The minimum and smallest
direct loser may also be returned in that order. The native tournament
tree and its ordered-output continuation verify both outputs, including
the lift to the original pair-minima comparison model. In the ordered
variant the tree preserves the champion label as well as the scanned
smallest direct loser; projection to the second output preserves every
comparison on the legal path.~◻

]
The two exact announcements give $A_2\(2 m\)= 2 m + d - 2$, since the
other announcement costs $m$. For $m = 2\,3$ the new formula recovers
exactly the native finite table entries 3 and 6.

= Ordinary rank two and exact worst-announcement saving
<ordinary-rank-two-and-exact-worst-announcement-saving>
#block[
#strong[Theorem 4]. #emph[For every $m gt.eq 2$, with
$d = ceil(log_2 m)$,
$ U_2\(2 m\)= 2 m + d - 1\,#h(2em) A_2\(2 m\)= 2 m + d - 2\, $ and
therefore $U_2\(2 m\)- A_2\(2 m\)= 1$.]

]
The ordinary second-element comparison value is classical. The native
proof here uses the same adversary and tournament tree, so the ordinary
and announced optima are obtained in the identical legal-path model.

#block[
#emph[Proof.] Set $n = 2 m$ and $L = d + 1$. In the absence of an
announcement, run the weighted undefeated-component adversary from the
preceding section. A short prefix now means $C < n + L - 2$. If there
are two undefeated roots, they can be placed first and second in either
order, regardless of their pair membership. Otherwise there is one root
with weight $n$, at least $L$ direct children, and $C = n - 1 + E$
implies $E lt.eq L - 2$. At least two clean children remain, without
excluding a matching partner. Each gives a different feasible second
element by placing the root first and the child second. The same
short-prefix argument therefore forces at least
$n + L - 2 = 2 m + d - 1$ comparisons on a legal input.

For the upper bound, apply the balanced tournament to all $n$ keys
directly. The $n - 1$ tournament matches and at most $L - 1$ further
comparisons among the champion's direct losers suffice, giving
$n + L - 2$. Both constructions are native theorems.

The only feasible rank-two announcements are zero and one; their exact
counts are $2 m + d - 2$ and $m$, respectively. For $m gt.eq 2$,
$d gt.eq 1$ and the larger count is $2 m + d - 2$. Subtraction gives the
stated exact one-comparison saving. Its normalized value is
$1\/\(2 m\)$, which tends to zero. This proves the fixed-rank-two case,
not the supremum over ranks in Conjecture 7.3 of @qin.~◻

]
= Full-pair announcements at general even rank
<full-pair-announcements-at-general-even-rank>
Let $r gt.eq 1$ and $2 r lt.eq m$. We now select rank $k = 2 r$ and are
told that $r$ complete matched pairs occur among the $2 r$ smallest
keys. Write $C_r\(m\)$ for the exact worst-case ordinary deterministic
comparison complexity of selecting rank $r$ from $m$ distinct keys. This
time the announcement means that every key below or at the target
belongs to a complete pair.

#block[
#strong[Theorem 5] (Full-pair sandwich). #emph[For every $m\,r$ with
$1 lt.eq r$ and $2 r lt.eq m$,
$ C_r\(m\)+ 1 lt.eq A_(2 r\,r)\(2 m\)lt.eq C_r\(m\)+ r . $ Both bounds
hold for the original legal-path model. For example, $C_2\(4\)= 4$
implies $5 lt.eq A_(4\,2)\(8\)lt.eq 6$. No equality is asserted for this
eight-key case.]

]
#block[
#emph[Upper bound.] Choose one endpoint of each of the $m$ pairs as its
representative, independently of the input order. The $r$ smallest
representatives belong to exactly the $r$ complete pairs below or at the
target rank. Run an optimal ordinary rank-$r$ comparison tree on the
representatives. It uses at most $C_r\(m\)$ comparisons. Its leaf
determines not only the label $w$ of the $r$th representative but also
the entire set of $r$ smallest representatives.

Here is the latter assertion in a form that matches the formal proof.
Fix a transcript leading to a correct leaf with output $w$. For each
feasible total order $p$ of representatives let $P_p$ consist of the
labels strictly before $w$. Each such set has size $r - 1$. Suppose that
two feasible orders $p\,q$ have different before sets. Their union
$S = P_p union P_q$ is closed under any predecessor constraint common to
both orders: if an answered comparison puts $a$ before $b$ and $b in S$,
then at least one of $p\,q$ puts $b$ before $w$, so that same order puts
$a$ before $w$. Moreover no constraint puts $w$ before an element of
$S$, or an element outside $S union { w }$ before $w$. Consequently the
order that lists $S$ first in order $p$, then $w$, then all others in
order $p$, respects every answer of the original transcript. It puts
strictly more than $r - 1$ representatives before $w$, contradicting
correctness of the leaf for rank $r$.

Thus the before set, and hence the set obtained by adjoining $w$, is
fixed at a correct feasible leaf. One may annotate the leaf with this
set once and for all, without any additional input comparisons. Leaves
with no feasible representative order are irrelevant. The formal
annotation constructs the set from a feasible completion and proves that
all completions agree.

The full-pair promise identifies these $r$ selected pairs with the top
$2 r$ keys. The largest selected representative is $w$. To obtain the
largest of all $2 r$ keys it now suffices to compare the current maximum
(initially $w$) with the other endpoint of each of the $r$ selected
pairs. Exactly $r$ extra comparisons suffice, and the resulting maximum
is the key of rank $2 r$. This establishes the upper bound.~◻

]
#block[
#emph[Lower bound.] Restrict the legal inputs to orders in which each
matched pair is a contiguous block of two keys. Let the order of the $m$
blocks be arbitrary, and initially orient each block by a fixed label
convention. Every such order realizes the full-pair announcement. For
any correct announced selector $T$, simulate $T$ with a tree on the $m$
block representatives: a comparison across distinct blocks becomes the
corresponding representative comparison, while a comparison within a
block has a fixed answer and is removed (including identical-key
queries). The pair of the original output is an ordinary rank-$r$
output, since the key of rank $2 r$ is the latter endpoint of the $r$th
block.

The compressed comparison tree therefore solves ordinary rank-$r$
selection on every block order. In particular, some block order requires
at least $C_r\(m\)$ cross-block comparisons. On every such oriented
block input the original trace must include an internal comparison in
the output block. Otherwise reverse just the orientation of that block.
Every compared distinct-block outcome remains unchanged, and every
within-block outcome outside the reversed block remains unchanged; the
same-label outcome is also unchanged. Yet the correct returned endpoint
changes, contradicting correctness of $T$. This modification preserves
the full-pair promise. Thus on a block order attaining the compressed
lower bound the original tree uses at least one additional comparison,
yielding $C_r\(m\)+ 1$.

The native proof compresses trees and verifies their path-cost identity
for contiguous block orders, and it suffices there to prove that the
trace contains a same-block query; the orientation argument supplies
this necessary extra comparison. The exact representative optimum and
full-pair legal model are explicit in the theorem.~◻

]
When $r = 1$ the sandwich gives $C_1\(m\)+ 1 = m$, recovering the
already proved rank-two announcement-one optimum. For $m = 4\,r = 2$,
the native ordinary rank-two theorem evaluated at four representative
keys gives $C_2\(4\)= 4$, and hence the stated interval $\[5\,6\]$. For
larger $r$ the width of the displayed interval is $r - 1$\; the
general-rank worst-announcement comparison question remains unresolved.

= Formal proof and reproducibility
<formal-proof-and-reproducibility>
The native model uses distinct labels represented by a finite type of
$2 m$ keys and injective position maps. The fixed pair partition, legal
orders, constraints, decision trees, actual comparison cost, and target
rank are explicit. The finite 54-module certificate development has 43
actual native axiom reports; the rank-two announcement-one theorem adds
six modules and ten reports; announcement zero first adds four modules
and twelve reports, then eleven modules and thirty actual successful
native axiom reports for the exact theorem (including six final
independent-import reports), and then five ordered-output modules with
ten actual successful native axiom reports (including five final
independent-import reports), then five ordinary-rank-two modules with
eleven reports, and eight full-pair modules with fifteen reports. The
full development therefore has 93 native source modules; all audited
declarations use only standard Lean axioms or subsets thereof.

Principal declarations under `MatchingCount` are

- `exact_certified`, `exact_path_model`\;

- in `RankTwo`, `baseline_path_lower`, `arbitrary_rank2_ann1_actual` and
  `ordered_top2_exact`.

The latter lifts a second-rank tree to an ordered tree by a fixed
partner lookup without changing its comparison trace, and projects
ordered trees back to second-rank trees for the matching lower bound.
The new announcement-zero declarations are
`AnnZero.``feasible_path_lower`, `AnnZero.``ordered_baseline_lower` and
`AnnZero.``upper_reduction` in the rank-two namespace. The last theorem
is a parametric upper-tree reduction for any correct smaller selection
tree. The exact extension in `AnnZero.ExactCandidate` uses
`exact_rank2_ann0_paths`, `exact_lower_candidate`, and `balanced_upper`.
Its parameter `LeastExponent m d` means precisely that $d$ is the least
exponent with $m lt.eq 2^d$. The first-defeat invariant, damage-count
injection, short-prefix completions and tournament witness are
formalized, not supplied by an external solver. The ordered extension
proves `ordered_rank2_ann0_exact`, with the native ordered tournament,
ordered lifting and projection to second-only selection. The ordinary
and worst-announcement declarations are `ordinary_rank2_exact` and
`worst_rank2_announcement_exact`, including the exact one-comparison
saving. The namespace `MatchingCount.FullPair` contains
`full_pair_sandwich`, `before_set_fixed`, `full_pair_selector_upper`,
`full_pair_lower_reduction`, and the eight-key bound. Lean 4.38.0-rc2
and Mathlib are pinned; exact source and artifact details accompany the
proof.

The finite table reveals a distinction between a particular announced
count and its worst-case choice. The rank-two theorem establishes exact
one-comparison worst-announcement saving at that fixed rank. The
full-pair sandwich treats a particular announcement at general even
rank; neither result establishes the required uniformity in the target
rank of Conjecture 7.3 of @qin.

#bibliography("references.bib", title:"References", style:"ieee")
