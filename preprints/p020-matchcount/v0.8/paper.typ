#set page(paper:"a4",margin:(x:24mm,y:23mm), numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.")
#align(center)[#text(size:19pt,weight:"bold")[Exact matching-count selection depths, endpoint bounds and a dense-rank lower bound]

#text(size:9pt)[29 December 2026 · Version 0.8]]
*Abstract.* Fix a perfect matching on $2m$ distinct unordered keys and announce the number of matched pairs among the $k$ smallest keys. The exact comparison counts for all initially admissible ranks and announcements on two, four and six keys are determined. At rank two for $m>=2$, announcement one costs $m$, and announcement zero costs $2m+ceil(log_2 m)-2$ for selecting the second or returning the first two in order. Ordinary second-selection costs exactly one more, so the worst-announcement saving is exactly one. For full-pair announcement $r$ at even rank $2r<=m$, we prove $C+2<=A_(2r,r)\(2m\)<=C+r$ for $r>=2$, exact $C+2$ for $r=2$ and six for eight keys where $C$ is ordinary rank-$r$ selection on $m$ representatives. The new parity-dependent worst-announcement lower bound, penultimate zero-saving theorem, and conditional group-screening comparison-tree composition are also verified in Lean. The native linear selector now discharges the screening hypothesis, and the finite endpoint modulus proves vanishing relative worst-announcement saving at sublinear distance from either endpoint. A separate live-leaf argument gives the worst-announcement lower bound $3m-1-ceil(log_2 m)$ at the original rank $k=m$ for $m>=3$. A weighted adversary improves this to $3m-1-ceil(log_2 m)+floor(m/96)$ for $m>=32$, using integer mass symmetry, a fresh-query gain, and an attained legal path. We extend the weighted lower bound to every original lower-half rank using the exact modal announcement by top-set count. For the restricted family of strategies that compare all matched pairs first, a separate legal-prefix bound gives median cost at least $3m-1+floor((m+1)/4)-ceil(log_2 m)$.

*Keywords:* deterministic selection, comparison trees, matching count, finite certificates.

= The conditional comparison model
<the-conditional-comparison-model>
Qin and Sun #cite(<qin>), Section 7.1, consider selection of rank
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

Qin and Sun #cite(<qin>), Conjecture 7.3, ask whether
$ limsup_(m arrow.r oo) max_(1 lt.eq k lt.eq m) frac(U_k\(2 m\)- A_k\(2 m\), 2 m) = 0 . $
Their Proposition 7.4 connects that conjecture to the asymptotic
deterministic median constant. The finite exact table and the rank-two
promises analyzed here address restricted instances of that problem.

= Exact finite table
<exact-finite-table>
#block(breakable: false)[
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
implicit in Qin and Sun #cite(<qin>), Proposition 7.4.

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
not the supremum over ranks in Conjecture 7.3 of #cite(<qin>).~◻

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
$2 lt.eq r$ and $2 r lt.eq m$,
$ C_r\(m\)+ 2 lt.eq A_(2 r\,r)\(2 m\)lt.eq C_r\(m\)+ r . $ Both bounds
hold for the original legal-path model. In particular,
$A_(4\,2)\(2 m\)= C_2\(m\)+ 2$ for $m gt.eq 4$, and the eight-key case
is exactly $A_(4\,2)\(8\)= 6$. For $r = 1$, the earlier exact value is
$C_1\(m\)+ 1 = m$.]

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
#emph[Strengthened lower bound for $r gt.eq 2$.] Restrict initially to
orders in which every pair is a contiguous block, of two keys in fixed
label orientation, and the $m$ blocks are arbitrarily ordered. Each such
order realizes the full-pair announcement. Simulate a correct selector
by a representative comparison tree. A within-block query has a fixed
answer and is removed; across-block queries are answered by comparing
the representatives of those blocks. Memoize the answer for each
unordered pair of distinct blocks, in a canonical label orientation,
reversing the Boolean answer when the original query uses the opposite
orientation. Consequently the representative tree consumes just one
comparison for each distinct unordered block pair asked on the original
path. This simulation is a deterministic finite tree: its internal state
consists of the original node and the finite table of answers already
obtained. Its output is the block containing the original output. It
selects rank $r$ correctly on every order of the $m$ blocks, since the
original target is the latter endpoint of the $r$th block.

Fix any such block order, let $j$ be the $r$th block, and $i$ its
predecessor, the $\(r - 1\)$st block. The original trace must include an
internal comparison of the two distinct endpoints of $j$. Otherwise
flipping their order preserves all answers, including same-label
queries, but changes the target. This costs one comparison discarded by
the simulation.

If the trace includes an internal comparison of the endpoints of $i$,
the simulation discards a second comparison. If at least two occurrences
of comparisons between $i$ and $j$ appear on the trace, their canonical
block-pair key agrees; memoization discards at least one of those
occurrences in addition to the internal comparison of $j$.

We show that the remaining case cannot occur. Suppose there was no
internal comparison in $i$ and at most one comparison between $i$ and
$j$. There is an endpoint $x$ of $i$ that is not incident to any queried
edge between the two blocks. Move $x$ from its current position to
position $2 r$ in the total key order, shifting the intervening keys one
position earlier. The set of the first $2 r$ keys is unchanged; thus the
announcement remains legally $r$, although the new order need not have
contiguous blocks. The only strict comparisons whose outcomes can change
are between $x$ and a key it passed. All keys passed belong to $i$ or
$j$, and neither a distinct-endpoint comparison within $i$ nor a
comparison incident to $x$ with $j$ was queried. Hence every actual
answer on the original trace is preserved. The new target is $x$,
distinct from the old target in $j$, a contradiction.

For every contiguous block order, therefore, the memoized representative
tree uses at least two fewer comparisons than the original trace. Since
it is a correct representative selector, some block order costs at least
$C_r\(m\)$ comparisons. The original trace for that legal input costs at
least $C_r\(m\)+ 2$. This proves the lower bound. For $r = 1$, the
argument requiring a penultimate block does not apply, but the internal
comparison of the winning block alone gives $C_1\(m\)+ 1 = m$.~◻

]
For $m = 4\,r = 2$, the native ordinary rank-two representative optimum
is $C_2\(4\)= 4$, so the upper and lower bounds coincide at six
comparisons. More generally they coincide for $r = 2$ for every
$m gt.eq 4$. For $r gt.eq 3$, the interval has width $r - 2$\; no
general exact value or rank-uniform conjecture is asserted.

= A general worst-announcement lower bound
<a-general-worst-announcement-lower-bound>
The same comparison-tree model is defined for all ranks
$1 lt.eq k lt.eq n = 2 m$, not only the lower half of ranks in the
original question. The next lower bound holds throughout the nonfinal
ranks and, in particular, for every original rank $k lt.eq m$.

#block[
#strong[Theorem 6] (Parity-dependent worst-announcement bound).
#emph[For $1 lt.eq k < n = 2 m$, the announcement
$r = ⌊\(k - 1\)\/2 ⌋$ is feasible and
$ A_(k\,r)\(n\)gt.eq cases(delim: "{", n - 1\, & k upright(" odd")\,, n - 2\, & k upright(" even") .) $
Consequently these inequalities also hold for the worst feasible
announcement at rank $k$.]

] <thm:parity>
#block[
#emph[Proof.] Fix a legal order with target of rank $k$ and top set $B$
of cardinality $k$. Charge each comparison between distinct keys to the
smaller key if both endpoints belong to $B$, and to the larger key
otherwise. Identical-key queries receive no charge. If a key $x$
precedes the target, it must be compared to some larger member of $B$:
without such a comparison, moving $x$ down to rank $k$ preserves the top
set, all answers and the announcement but changes the correct output.
Thus all $k - 1$ earlier keys receive distinct labels as charges.
Likewise, an outside key $y$ that may legally be promoted to rank $k$,
replacing the old target in the top set, must receive a charge: if not,
no queried comparison between $y$ and a key passed during that promotion
changes its outcome. This would preserve the trace while changing the
output. These two classes of charged labels are disjoint, and a query
receives at most one label.

If $k = 2 r + 1$ is odd, order all pairs as consecutive two-key blocks.
The first $r$ pairs are complete in $B$\; only the first endpoint of the
next pair occurs there. Promoting any outside key to rank $k$ removes
that single endpoint and substitutes another singleton, so the number of
complete pairs remains $r$. Every one of the $n - k$ outside keys
receives a charge, giving $\(k - 1\)+\(n - k\)= n - 1$.

If $k = 2 r + 2$ is even, put $r$ complete consecutive pairs first, then
the first endpoint of pair $r + 1$, the first endpoint of pair $r + 2$
as the target $w$, and the remaining endpoint $u$ of pair $r + 1$
immediately after the target. List the rest consecutively in their
original pair order. There are $r$ complete pairs in $B$. Every outside
key except $u$ is eligible for promotion: after the target is replaced
the single endpoint of pair $r + 1$ remains without its mate. Hence at
least $\(k - 1\)+\(n - k - 1\)= n - 2$ distinct labels are charged. In
both cases this fixed order is an actual legal input, regardless of the
tree, and the charging proof bounds its actual path length.~◻

]
In the even case the local certificate is exact at the selected order.
Compare each member of $B without { w }$ to $w$ and compare $w$ to every
key outside $B union { u }$, with the directions just prescribed. There
are $n - 2$ comparisons. For any legal completion of this transcript,
either $u$ follows $w$ and $w$ is the target, or $u$ precedes $w$. In
the latter case the first $k$ keys are $\(B without { w }\)union { u }$,
containing $r + 1$ complete pairs rather than the promised $r$, a
contradiction. Thus the transcript determines $w$. This is a single
correct leaf certificate, not a worst-case algorithm of depth $n - 2$.
The formal negative control removes the promise and invalidates the
deduction.

= Ordinary reversal and penultimate selection
<ordinary-reversal-and-penultimate-selection>
Reversal of total orders induces a comparison-tree involution in the
absence of an announcement. For each nontrivial comparison the branch
taken is reversed, with identical-label queries kept unchanged. The
number of comparisons and the output label are preserved under reversal
of the input order, which sends rank $k$ to rank $n + 1 - k$.
Consequently ordinary deterministic path optima are equal at those two
ranks. Reversal need not transfer an arbitrary matching-count
announcement: the top set in the reversed order comes from the opposite
end of the original order, and its complete-pair count is not in general
determined by the former count. A finite four-key negative control
verifies this failure for the original predicate.

#block[
#strong[Theorem 7] (Zero saving at the penultimate rank). #emph[For
$m gt.eq 2$ and $d = ⌈ log_2 m ⌉$, the rank $2 m - 1$ in the
extended model admits a single feasible announcement $m - 1$, and
$ U_(2 m - 1)\(2 m\)= A_(2 m - 1\,m - 1)\(2 m\)= 2 m + d - 1 . $]

] <thm:penultimate>
#block[
#emph[Proof.] The top $2 m - 1$ keys exclude only the largest key. Its
matched pair is the unique pair not entirely in the top set. Hence the
announcement is $m - 1$ on every total order and imposes no restriction.
Ordinary reversal of the rank-two exact result gives the displayed
ordinary optimum. As the feasible orders for the announced tree are
exactly all ordinary orders, the identical exact upper and lower bounds
hold in the announced model.~◻

]
The penultimate-rank theorem is outside the lower-half range of the
original rank-uniform conjecture. It is included to clarify the role of
the promise rather than as a claimed solution of that conjecture.

The six-module general lower-bound increment includes the native
original legal-path statement
`MatchingCount.GeneralLower.``worst_announcement_nonfull` and
`even_star_certificate`, with 21 standard-axiom reports (16 in the
independent import). The two-module ordinary reversal increment proves
`MatchingCount.Reversal.``path_exact_reverse`,
`pen_announcement_unique`, \ and `penultimate_exact_no_saving`, with 13
standard-axiom reports (nine in the independent import). The native rank
index starts at zero, so an even native index denotes an odd rank in the
displayed lower bound.

= A conditional group-screening upper bound
<a-conditional-group-screening-upper-bound>
For positive integers $k lt.eq s$, write
$upright(S e l e c t B o u n d)\(s\,k\,D\)$ for the existence of an
ordinary deterministic comparison tree that selects rank $k$ among $s$
distinct keys and costs at most $D$ on every total order. The following
composition theorem reduces selection on a larger instance to smaller
ordinary selectors, without assuming that the matching provides
additional information.

#block[
#strong[Theorem 8] (Group screening). #emph[Let $n$ labels be
partitioned into $g$ nonempty pairwise disjoint groups covering all
labels, each of size at most $b$. Suppose $1 lt.eq k lt.eq g$ and
$k lt.eq n$. Assume $upright(S e l e c t B o u n d)\(g\,k\,C\)$ and, for
every integer $s$ with $k lt.eq s lt.eq k b$, assume
$upright(S e l e c t B o u n d)\(s\,k\,D\)$. Then
$ upright(S e l e c t B o u n d)\(n\,k\,n - g + C + D\). $]

] <thm:group>
#block[
#emph[Proof.] Find a minimum of each group by a scan. This requires
exactly the sum of the group sizes minus the number of groups, namely
$n - g$ comparisons. Run the given rank-$k$ selector on the $g$ group
minima. A correct feasible leaf determines the whole set of $k$ smallest
minima, by the before-set argument for the full-pair upper bound. This
leaf annotation is independent of the actual hidden order, and entails
no extra comparisons.

Keep the original groups corresponding to those $k$ minima and take
their union $S$. Any label in an unselected group is above the minimum
of that group; the latter is greater than the selected $k$th minimum.
There are already $k$ distinct minima no greater than that selected
minimum, so such a label cannot be among the original first $k$ keys.
Thus $S$ contains every one of the original first $k$ keys, and
$k lt.eq\|S\|lt.eq k b$. Select rank $k$ on $S$ using its assumed finite
selector, which has cost at most $D$. A fixed bijection between its
labels and the actual visible candidate labels gives the lifted tree.
Its target agrees with that of the original problem because the original
first $k$ keys all belong to $S$. The total cost is at most
$n - g + C + D$.~◻

]
For a nonnegative integer $L$, define
$upright(L i n e a r S e l e c t i o n)\(L\)$ as the following
hypothesis: $upright(S e l e c t B o u n d)\(s\,j\,L s\)$ holds for
every $s\,j$ with $1 lt.eq j lt.eq s$. A direct corollary of the
composition theorem is the following conditional statement. If
$b gt.eq 1$ and $\(g - 1\)b < n lt.eq g b$, a partition into $g$
consecutive groups of labels, all nonempty with sizes at most $b$,
exists. Under $upright(L i n e a r S e l e c t i o n)\(L\)$ one has
$ upright(S e l e c t B o u n d)\(n\,k\,n - g + L g + L k b\)#h(2em)\(1 lt.eq k lt.eq g\,med k lt.eq n\). $
The ordinary tree bound transports to the original even-size comparison
model when $n = 2 m$. The hypothesis
$upright(L i n e a r S e l e c t i o n)\(L\)$ is explicit at the level
of this composition theorem. In the following section we discharge it
with a native linear selector; the conditional statement remains valid
for arbitrary improved selectors.

The seven-module native increment establishes
`MatchingCount.SelectionLift.``group_screening_upper`,
`linear_screening`, and `bound_to_original`. The construction verifies
actual group-minimum traces, leaf annotation, candidate rank containment
and the label-embedding cost and output identities, not access to the
hidden ranks. The independent import reports 24 standard-axiom checks
(49 across the successful increment reports). It verifies a four-key
instance, nonidentity label embedding and negative controls for
hidden-index misuse and an incorrect group choice.

= An unconditional linear selector in the same model
<an-unconditional-linear-selector-in-the-same-model>
The hypothesis in the group-screening corollary is now discharged inside
the comparison-tree formalization. The ordinary linear selection theorem
is classical: Blum, Floyd, Pratt, Rivest and Tarjan #cite(<bfprt>) proved linear
worst-case comparison bounds in 1973, with refined bounds for extreme
ranks. Our purpose is to provide an actual selection tree and an
explicit integer constant in the identical model used for the
matching-count promise, rather than to sharpen the classical constant.

#block[
#strong[Theorem 9] (Native linear selection). #emph[For every
$n gt.eq 1$ and $1 lt.eq k lt.eq n$ there exists an ordinary
deterministic selection tree on $n$ labels whose actual comparison count
on every total order is at most $100 n$. Equivalently,
$upright(L i n e a r S e l e c t i o n)\(100\)$ holds.]

] <thm:linear>
#block[
#emph[Proof.] Use strong induction on $n$. For $n lt.eq 120$, insertion
sorting makes at most $n\(n - 1\)\/2 lt.eq 60 n$ comparisons, and
returning the label of rank $k$ after sorting gives the base case.

For $n > 120$, let $g = ⌊ n\/5 ⌋$. Partition into $g$
disjoint complete groups of five labels, leaving fewer than five
ungrouped labels temporarily aside. Sort each group by a tree of at most
ten comparisons and keep its median, costing at most $10 g$. Recursively
select the median of those $g$ medians, at rank
$a = ⌊\(g + 1\)\/2 ⌋$, at cost at most $100 g$. Let $v$ be
the zero-based rank of the chosen pivot among all $n$ original labels.
At least three elements in each group whose median is no greater than
the pivot are no greater than the pivot; an analogous statement holds
for medians no smaller than the pivot. The groups are disjoint, so
$ 3 a lt.eq v + 1\,#h(2em) 3\(g - a + 1\)lt.eq n - v . $ These
inequalities, with the integer definition of $g$, imply
$ 10 v lt.eq 7 n + 12\,#h(2em) 10\(n - 1 - v\)lt.eq 7 n + 12 . $

Compare the pivot with every other label, at cost $n - 1$. The lower and
upper partition label sets obtained on this path have sizes $v$ and
$n - 1 - v$. If the pivot is the target, return it. Otherwise recurse on
the required side, selecting the same rank in the lower side, or the
appropriate rank measured from the largest in the upper side using
ordinary reversal. The recursive label maps are determined by observed
comparison answers; there is no dependence on the hidden order beyond
the transcript. Both possible subproblem sizes are strictly smaller than
$n$, and the cost is at most $100 s$ with $s = max\(v\,n - 1 - v\)$. The
total path cost therefore satisfies
$ 10 g + 100 g +\(n - 1\)+ 100 s lt.eq 100 n $ for $n > 120$, using
$g lt.eq n\/5$ and $10 s lt.eq 7 n + 12$. This establishes the
induction. The formal construction realizes the entire finite tree,
including the partition-dependent continuation and reversal on the
selected upper side, and proves the comparison count on every actual
path.~◻

]
As a consequence, the earlier interval-group corollary now supplies the
unconditional ordinary selector bound $ n - g + 100 g + 100 k b $
whenever $1 lt.eq k lt.eq g$, $k lt.eq n$, $b gt.eq 1$ and
$\(g - 1\)b < n lt.eq g b$. The conditional composition theorem itself
is retained, since selectors with better constants or nonuniform bounds
can be substituted directly.

= An endpoint modulus for worst-announcement saving
<an-endpoint-modulus-for-worst-announcement-saving>
Write $n = 2 m$ and $j = min\(k\,n - k + 1\)$, the distance of the
requested rank from its nearer endpoint, counting the endpoint itself.
We prove a finite quantitative version of vanishing relative saving for
these ranks. The exact optima are part of the theorem, not an assumption
about the existence of minimax trees.

#block[
#strong[Theorem 10] (Endpoint modulus). #emph[For integers
$1 lt.eq k < n$, $M gt.eq 1$, suppose $ 160000 M^2 j lt.eq n . $ There
exist an exact ordinary path optimum $C = U_k\(n\)$ and an exact worst
feasible-announcement optimum $W = A_k\(n\)$, with
$ W lt.eq C\,#h(2em) M\(C - W\)lt.eq n . $ Here for ranks beyond the
original lower half, the maximum is taken over the actual feasible
announcements, not over all integers from zero to
$⌊ k\/2 ⌋$.]

] <thm:endpoint>
#block[
#emph[Proof.] First note that exact finite optima exist.
Theorem~9 supplies a finite correct tree of cost at most
$100 n$, which is also correct on the subdomain of orders consistent
with any feasible announcement. The set of admissible worst-path bounds
is therefore a nonempty subset of the natural numbers, with a least
member. Its minimizer realizes the exact upper bound and excludes every
strictly smaller uniform bound. For every feasible announcement its
optimum is no greater than the ordinary optimum, by restriction of an
ordinary correct tree. At least one announcement is feasible, and all
these values belong to the finite set ${ 0\,dots.h\,C }$. Their nonempty
finite set of values has a maximum $W$, attained by some feasible
announcement. This establishes existence in the actual path model,
including the nonvacuous lower-bound characterization.

Use ordinary reversal, not reversal of the promise, to apply the
unconditional interval selector to rank $j$. For any $g\,b$ satisfying
$j lt.eq g$, $b gt.eq 1$ and $\(g - 1\)b < n lt.eq g b$, this gives
$ C lt.eq n - g + 100 g + 100 j b . $ By Theorem~6, a
particular legal announcement has optimum $A gt.eq n - 2$, and
consequently $W gt.eq A$. Hence
$ C - W lt.eq C - A lt.eq 99 g + 100 j b + 2 . $ Take $b = 400 M$ and
$g = ⌈ n\/b ⌉$. The size hypothesis guarantees $j b lt.eq n$,
so $j lt.eq g$, and $g b lt.eq n + b - 1$. In particular
$400 M g lt.eq n + 400 M$. Multiplying the preceding gap estimate by
$400 M$ yields
$ 400 M\(C - W\) & lt.eq 99\(400 M g\)+ 100\(160000 M^2 j\)+ 800 M\
 & lt.eq 199 n + 40400 M lt.eq 400 n\, $ where the last inequality
follows already from $160000 M lt.eq n$. Division by $400$ proves the
integer modulus.~◻

]
For any sequence of nonfinal ranks with $j\/n arrow.r 0$, the relative
worst-announcement saving tends to zero: fix a positive tolerance and
choose an integer $M$ with $1\/M$ smaller than it. Eventually
$160000 M^2 j lt.eq n$ and Theorem~10 bounds the normalized
gap by $1\/M$. This is the immediate asymptotic consequence of the
formal finite modulus. In the original half-rank range
$1 lt.eq k lt.eq m$ it proves the vanishing relative saving for every
sequence $k = o\(n\)$\; the corresponding near-upper-end ranks are
covered in the extended model by the ordinary reversal in the
upper-bound proof. The theorem does not establish the required
uniformity over ranks of positive limiting proportion $k\/n$. The rank
$n$ itself is not in the displayed modulus; there the sole announcement
is all $m$ pairs.

The native linear-selection development uses a genuine median-of-five
tree, label-preserving lifting of the recursive selectors, actual
partition label sets and the checked integer induction budget. The
principal declarations are under `MatchingCount.SelectionLift`:

- `linear_select_100`, `unconditional_interval_screen`\;

- `endpoint_gap`, `endpoint_epsilon`\;

- `exact_exists`, `worst_exact_exists`\;

- `endpoint_worst_modulus`, `endpoint_modulus_exists`.

The last theorem returns the exact ordinary and worst-announced path
optima and the modulus together, without an assumed optimal tree. The 36
reports in the final independent import include the full actual tree
constructions, the exact-optimum existence, and finite positive and
negative controls. The classical linear selection mechanism is not a new
comparison bound; its formal implementation here removes the previous
hypothesis in the matching-count argument.

= A leaf-count lower bound at dense ranks
<sec:dense-leaves>
A legal top set is the set of the $k$ smallest labels of a total order
satisfying the announcement. Distinct top sets need not have distinct
selected labels. Nevertheless the following stronger separation holds
for full comparison paths.

#block[
#strong[Theorem 11 (Legal-family leaf count).] Fix a human-indexed target $k$, $1 lt.eq k lt.eq 2 m$,
and a feasible announcement. Let $cal(I)$ be any collection of
realizable top sets for that rank and announcement. If a correct
deterministic comparison tree has cost at most $C$ on every legal input,
then $ \|cal(I)\|thin 2^(k - 1) lt.eq 2^C . $ Consequently, for the
announcement $r$ and $s = k - 2 r gt.eq 0$,
$ binom(m, r) binom(m - r, s) 2^(s + k - 1) lt.eq 2^C . #h(1em) "(1)" $

]
#block[
#emph[Proof.] For any order $p$ on the labels, let $B$ consist of its
first $k$ labels and $w$ denote the answer, that is, its $k$th label. If
a label $x in B without \{w\}$ is never compared on the path against a
larger label of $B$, move $x$ to the last position in $B$, sliding the
intervening labels forward by one position. The set $B$ and the
announcement are unchanged. Every queried comparison is also unchanged:
only comparisons between $x$ and a previously larger label of $B$ could
change. The correct selected label, however, changes from $w$ to $x$.
This contradiction proves that every earlier label has at least one
recorded comparison upward within $B$. Such comparisons can be charged
to their smaller endpoints; one comparison receives at most one charge.

Suppose a second legal order follows the same path. Its answer label is
still $w$. Every earlier label of the first order has a trace of
recorded upward comparisons leading to $w$: successively follow a larger
label inside $B$ until there are no more; finiteness and the preceding
property force termination at $w$. The same comparisons are true in the
second order, so all these labels are still among its first $k$. Thus
the two top sets coincide. This proves leaf separation by the top set,
not merely by the output label.

Fix $B in cal(I)$ and restrict attention to all legal orders with this
top set. At each decision node delete comparisons whose outcome is
forced by the current restricted family; retain a node precisely if both
branches contain legal inputs of that family, and propagate the
appropriate restriction down each branch. The resulting pruned tree is
still correct on the family and has both children live at every retained
node. The preceding demotion argument applies to this pruned tree
itself: demotions preserve $B$ and the promised count, so every one of
its legal paths contains at least $k - 1$ comparisons, one for each
charged earlier label. In any nonempty binary tree with both branches
live, a minimum root-to-leaf depth of $k - 1$ forces at least
$2^(k - 1)$ live leaves, by induction on this minimum depth. Therefore
the original tree has at least $2^(k - 1)$ distinct leaves occupied by
this family. No leaf is occupied by two different top sets. Their
contributions can be added, giving at least $\|cal(I)\|2^(k - 1)$ live
leaves overall.

The cost bound is only on legal paths, not necessarily the syntactic
height of unused subtrees. Truncate the original tree at depth $C$,
leaving evaluation unchanged on every legal input. The truncated tree
has height at most $C$, hence at most $2^C$ leaves. This proves the
first assertion.

To count realizable top sets for an announced $r$, choose $r$ pairs
whose two endpoints belong to the top set, choose $s$ more pairs from
the remaining $m - r$ pairs, and independently choose one endpoint of
each of the $s$ single pairs. This describes
$binom(m, r) binom(m - r, s) 2^s$ distinct top sets. Each is realizable
by placing its selected labels first in any fixed internal order and all
other labels afterwards. The specified top set has cardinality
$2 r + s = k$ and contains exactly $r$ full pairs. The preceding
inequality gives (1).~◻

]
#block[
#strong[Theorem 12 (A lower bound at the original median rank).] For $m gt.eq 3$ put $d = ceil(log_2 m)$ and
$r = floor((m+1)/4)$. Then this is a feasible announcement
at the original rank $k = m$, and
$ A_(m comma r)\(2 m\)gt.eq 3 m - 1 - d comma #h(2em) A_m\(2 m\)gt.eq 3 m - 1 - d . $
In particular, for eight keys and rank four with $r = 1$, the exact
comparison optimum exists and is at least nine.

]
#block[
#emph[Proof.] Set $s = m - 2 r$ and define
$ T\(r comma s\)= binom(2 r + s, r) binom(r + s, s) 2^s = frac(\(2 r + s\)! 2^s, \(r !\)^2 s !) . $
The chosen announcement is feasible, with $2 r + s = m$. We use the
strict integer estimate $ m T\(r comma s\)> 2^(2 m - 1) . #h(1em) "(2)" $
Here is an entirely finite algebraic induction for it. Write
$m = 4 t + 2 + b$ with $t gt.eq 0$ and $b in { 1 comma 2 comma 3 comma 4 }$, so
$r = t + 1$, $s = 2 t + b$. The bases $m = 3 comma 4 comma 5 comma 6$ give respectively
$m T = 36 comma 192 comma 800 comma 2880$, each greater than $2^(2 m - 1)$. When $m$
increases by four, $r$ increases by one and $s$ by two. The exact
factorial ratio is
$ T\(r + 1 comma s + 2\)= frac(4\(m + 1\)\(m + 2\)\(m + 3\)\(m + 4\), \(r + 1\)^2\(s + 1\)\(s + 2\)) thin T\(r comma s\). $
In each of the four residue classes,
$ \(m + 4\)\(m + 1\)\(m + 2\)\(m + 3\)\(m + 4\)gt.eq 64 m\(r + 1\)^2\(s + 1\)\(s + 2\). $
For completeness, subtract the right side and substitute
$m = 4 t + 2 + b$, $r = t + 1$, $s = 2 t + b$. The resulting polynomials
in $t$ for $b = 1 comma 2 comma 3 comma 4$ are, respectively,
$ 1 : 1272 + 2792 t + 1968 t^2 + 448 t^3\
2 : 1152 + 1920 t + 1056 t^2 + 192 t^3\
3 : 1616 + 2376 t + 1168 t^2 + 192 t^3\
4 : 4320 + 6128 t + 2880 t^2 + 448 t^3 . $ They are nonnegative. Hence
$\(m + 4\)T\(r + 1 comma s + 2\)gt.eq 256 m T\(r comma s\)$, and
$2^(2\(m + 4\)- 1) = 256 thin 2^(2 m - 1)$. This proves the strict
estimate (2) by induction.

Let $C$ bound every legal path for this announcement. By
Theorem~11, $T\(r comma s\)2^(m - 1) lt.eq 2^C$. Multiplying by
$m lt.eq 2^d$ and using (2) gives
$ 2^(3 m - 2) < m T\(r comma s\)2^(m - 1) lt.eq 2^(C + d) . $ Thus
$C + d gt.eq 3 m - 1$, proving the stated lower bound. The exact optimum
exists by the earlier finite-tree existence result; the worst feasible
announcement can only increase it. At $m = 4$, $r = 1$, $d = 2$, the
lower bound is nine. The argument does not assert that a tree of cost
nine exists.~◻

]
For the median rank $k = m$, this is a lower bound of order
$3 / 2 n - O\(log n\)$ for $n = 2 m$, unlike the linear bound
$2 m - O\(1\)$ from the general parity argument. It is not an
identification of the ordinary selection optimum nor a proof that the
relative information saving vanishes at positive-density ranks. Together
with the ordinary optimum existence theorem, it establishes an attained
pair of optima with $3 m - 1 - d lt.eq A_m\(2 m\)lt.eq U_m\(2 m\)$\; the
size of their difference in this regime remains open.

The native statements in `MatchingCount.DenseLeaf` are
`same_address_top`, `family_depth`, `family_cost_lower`,
`combinatorial_bound`, `median_path_exact_lower`, `median_worst_lower`,
and `median_worst_lower_exists`. The proof counts live leaves in actual
trees, preserves evaluation when forced branches are removed, and
charges comparisons in the pruned tree. Individual comparison orders are
realized by native finite placements; the subset counting argument uses
an injection of pair-choice tags into legal sets. The factorial-ratio
and residue-class induction use only exact natural-number arithmetic.
The eight-key control establishes existence with lower bound nine and
excludes an exact optimum of eight, not an equality at nine. The
nine-module addition includes 49 standard-axiom reports, 25 in the final
independent import.

= A weighted adversary for the median
<sec:weighted-median>
The leaf count in the preceding section treats all feasible initial
segments alike. A potential that also records the internal comparisons
gives a strictly stronger linear term. Here $m gt.eq 32$, the input has
$2 m$ labels, the target has human rank $m$, and the fixed announcement
is $r = floor((m+1)/4)$. Let $d$ be the least nonnegative
integer with $m lt.eq 2^d$.

#block[
*Theorem 13 (Weighted median bound).* Every correct comparison tree for this fixed
announcement has a legal path of cost at least
$ 3 m - 1 - d + floor(m/96) . $ Consequently the
worst-announcement optimum $W$ satisfies the same bound. The ordinary
optimum $C$ and $W$ are attained and $W lt.eq C$. For $m = 96$ the fixed
announcement $r = 24$ has an attained optimum at least $281$ (in
particular, $280$ is impossible).

]
#block[
#emph[Proof.] Write $H$ for the oriented comparison history: an ordered
pair $\(x\,y\)$ asserts that $x$ precedes $y$. As before, $B$ ranges
over the sets of $m$ initial labels containing exactly $r$ full
designated pairs. Call $B$ feasible at $H$ if there exists an injective
legal ranking with this initial segment respecting every constraint in
$H$. Let $c_H\(B\)$ count the connected components of the restriction to
$B$ of the undirected comparison graph, including isolated vertices.
Define an integer weight and potential
$ v_H\(B\)= cases(delim: "{", 2^(c_H\(B\)- 1)\, & B upright(" feasible")\,, 0\, & upright("otherwise")\,) #h(2em) Phi\(H\)= sum_B v_H\(B\). $
The component count in the formal proof is a fold of representatives:
start with the identity, and when both endpoints are in $B$ merge the
representative of the second endpoint into that of the first. The image
of $B$ loses exactly one representative in a genuine merge, so its
contribution is halved. Otherwise the weight is unchanged.

*Generic branches.*

For distinct labels $x\,y$, let $Phi_(+)$ and $Phi_(-)$ be the potential
at the two possible successor histories. Then
$ Phi\(H\)lt.eq Phi_(+) + Phi_(-) #h(2em) "(*)". $ Indeed a feasible set has some
legal realization and hence at least one feasible successor. Its
contribution is unchanged unless the query merges two different
components within $B$. In the latter case both orientations are
feasible: arrange the two connected components in either relative order,
while keeping the order within each component. More explicitly, sort by
membership in $B$, then by membership in the chosen component, then by
the original rank. This preserves the initial segment and all earlier
comparisons. Each successor weight is half the old weight. Thus there is
always a branch of potential at least $Phi\(H\)\/2$.

*A query touching a fresh pair.*

Call a designated pair touched if one of its labels occurred in a
nontrivial comparison. Suppose fewer than $floor(m/8)$ pairs
are touched and the next query $x\,y$ is nontrivial with $y$ in an
untouched pair. Put $A\,D\,L\,R$ for the current total weights of sets
containing both, neither, only $x$, and only $y$, respectively. Here
$A + D + L + R = Phi\(H\)$. Because $y$ is untouched, when both are in
$B$ their components are distinct; when neither is in $B$ both
orientations are feasible by reordering the isolated label in the
complement. For cross comparisons only the precedence from $B$ to its
complement is feasible. We have the exact integer identities
$ 2 Phi_(+) = A + 2 D + 2 L\,#h(2em) 2 Phi_(-) = A + 2 D + 2 R #h(2em) "(**)". $

We need no distributional hypothesis on the unknown ranking. For a set
$T$ of designated pairs containing every touched pair, permutations of
the remaining pairs and swaps within them fix all previous comparison
endpoints. They carry legal realizations bijectively to legal
realizations, preserving the full-pair count and the internal
representative component count. Consequently they preserve weights,
including zero weights. For any predicate on $B$ invariant under those
permutations, the mass of sets satisfying it and omitting a particular
free label is the same for every free label. Every size-$m$ set omits at
least $m - 2 abs(T)$ of the $2\(m -abs(T)\)$ free labels. Sum the masses
over free labels, reverse the order of the finite sums, and obtain
$ \(m - 2 abs(T)\)thin "mass"\(P\)lt.eq 2\(m -abs(T)\)thin "mass"\(P\,thin y in.not B\) #h(2em) "(***)". $
This is an integer double count with nonnegative weights, not an
independence assertion. Similarly each legal set has exactly $r$ empty
pairs (the number of full pairs), so at least $r -abs(T)$ of its free
pairs are empty. The corresponding inequality for a free pair $i$ is
$ \(r -abs(T)\)Phi\(H\)lt.eq\(m -abs(T)\)"mass"\(i upright(" empty")\). $

If $x\,y$ belong to the same pair, use $T$ equal to the touched pairs.
Since $m gt.eq 32$ and $r = floor((m+1)/4)$, we have
$m -abs(T)lt.eq 8\(r -abs(T)\)$. Hence $8 D gt.eq Phi\(H\)$. Summing
(\*\*) already yields $max\(Phi_(+)\,Phi_(-)\)gt.eq 9 Phi\(H\)\/16$.

If the pairs differ, include the pair of $x$ in $T$ as well. Then
$6 abs(T)lt.eq m$ and the predicates $x in B$ and $x in.not B$ are
invariant. Applying (\*\*\*) separately gives
$ 3 L gt.eq 2 A\,#h(2em) 3 D gt.eq 2 R . $ If $D gt.eq Phi\(H\)\/8$,
summing (\*\*) gives the desired bound. Otherwise $R lt.eq 3 D\/2$ and
$A lt.eq 3\(Phi\(H\)- D - R\)\/5$\; substitution into
$Phi_(+) = Phi\(H\)- A\/2 - R$ gives
$ Phi_(+) gt.eq 7 Phi\(H\)\/10 + 3 D\/10 - 7 R\/10 gt.eq 7 Phi\(H\)\/10 - 3 D\/4 > 9 Phi\(H\)\/16 . $
In either case a branch satisfies
$16 Phi_(upright("child")) gt.eq 9 Phi(H)$. The proof uses only the integer
versions of these inequalities.

*The terminal potential and progress.*

At a correct leaf with output $w$ and any feasible ranking, every member
of $B$ strictly preceding $w$ has a comparison pointing to another
member of $B$ of greater rank. Otherwise demoting it to rank $m$ retains
the full initial segment and the announcement and preserves the entire
history, while changing the correct output. Following the strictly
ascending comparisons therefore reaches $w$. All of $B$ is connected.
Moreover, for any other feasible ranking of this history, the same
chains force every member of $B$ to precede or equal $w$\; as the
initial segment has size $m$, it is exactly $B$. Thus at every reachable
correct leaf $Phi = 1$.

All $m - 1$ strict predecessors of $w$ must have occurred in nontrivial
comparisons. At least $ceil((m-1)/2)$ pairs have been
touched, in particular at least $floor(m/8)$. Define progress
to be the smaller of the number of touched pairs and
$floor(m/8)$. One query increases progress by at most two;
before the threshold, a strict increase requires a fresh pair. Choose a
positive-potential branch using (\*) at ordinary queries and the
stronger bound at fresh queries before the threshold. A self-query has a
forced outcome and changes neither potential nor progress. Following
this rule to a leaf gives an actual legal ranking compatible with the
chosen history; positive potential at the leaf supplies that ranking,
not merely a hypothetical answer sequence. If $f$ denotes the number of
fresh queries before the threshold and $C'$ is the actual path cost, we
have
$ floor(m/8) lt.eq 2 f\,#h(2em) Phi(emptyset)9^f lt.eq 2^(C') 8^f . $
Each full group of six such queries supplies at least a factor two
because $9^6 > 2 thin 8^6$. Thus
$ 2^(floor(m/96)) Phi(emptyset)lt.eq 2^(C') . $ At the empty
history all legal initial sets are feasible with $m$ isolated
components; by the preceding median count,
$Phi(emptyset)=abs(cal(B))2^(m - 1)$ and $m abs(cal(B))> 2^(2 m - 1)$.
Together with $m lt.eq 2^d$ this gives
$ 2^(3 m - 2 + floor(m/96)) < 2^(C' + d)\, $ hence the
asserted integer lower bound. The ordinary and worst optimum existence
theorem in the preceding section transfers this statement to attained
optima. For $m = 96$ one has $d = 7$, so the bound is $281$.~◻

]
In terms of the total input size $n = 2 m$, the median
worst-announcement lower bound is $\(3\/2 + 1\/192\)n - O\(log n\)$, a
direct arithmetic consequence of the finite theorem. This improves the
earlier median lower bound, but does not establish the corresponding
ordinary optimum or a nonzero asymptotic announcement gap. The
positive-density part of the original conjecture remains open.

*Formal verification.*

The fourteen additional Lean modules establish the component fold,
feasibility under priority reordering, pair symmetries, weighted double
counts, fresh gain, the terminal potential and the actual adversary
path. The final declarations include `weighted_median_worst_lower_sub`,
`weighted_median_exists`, and `weighted_median_cost_additive` in
`MatchingCount.WeightedLower`. The independent import audit reports 43
axiom inspections, with only the standard foundational axioms or subsets
thereof. These are native comparison-tree statements with feasible
announcements and attained costs, not performance simulations.

= A modal announcement at every lower-half rank

<sec:mode-weighted>

The preceding weighted argument was stated for the median. Here we

choose an announcement using the exact number of compatible top sets,

and retain a weighted lower bound over the entire original lower half of

the ranks.



Let there be $n = 2 m$ keys in $m$ known pairs, and let the human rank

of the requested key be $j$, where $1 lt.eq j lt.eq m$. For a top set of

size $j$ containing $r$ complete pairs, write $s = j - 2 r$ for the

number of singleton pairs and $z = m - j + r$ for the number of empty

pairs. The feasible announcement values are

$0 lt.eq r lt.eq floor(j/2)$, and the exact number of such top

sets is

$ A_r = A\(m,j,r\)= binom(m, r) binom(m - r, j - 2 r) thin 2^(j - 2 r) . $

Indeed, choose the complete and singleton pair categories, then one of

the two labels in every singleton pair. The empty pairs are the

remaining categories. This construction is bijective, including the

cases $r = 0$ or $s = 0$.



#block[

#strong[Lemma 1.] For $1 lt.eq j lt.eq m$, the largest maximizer of $A_r$

is $ r_(*) = ⌊frac(\(j + 1\)\(j + 2\), 4 m + 6)⌋ . $ There is one other

maximizer, $r_(*) - 1$, exactly when $\(j + 1\)\(j + 2\)$ is divisible

by $4 m + 6$.



]

#block[

#emph[Proof.] For adjacent feasible announcement values the exact ratio

is

$ A_(r + 1) / A_r = frac(s\(s - 1\), 4\(r + 1\)\(z + 1\)) = frac(\(j - 2 r\)\(j - 2 r - 1\), 4\(r + 1\)\(m - j + r + 1\)) . $

The denominator is positive. Comparing numerator and denominator, the

ratio is at least one precisely when

$ \(4 m + 6\)\(r + 1\)lt.eq\(j + 1\)\(j + 2\). $ The second form makes

the unimodality and the possible equality plateau immediate. The

displayed integer quotient is feasible: it is nonnegative and at most

$floor(j/2)$, since $j lt.eq m$  hence no out-of-domain

maximizer is needed. When the numerator is divisible, equality holds at

the transition from $r_(*) - 1$ to $r_(*)$, which are then the only two

maximizers. Otherwise the maximum is unique.~◻



]

The maximizer here concerns the #emph[count of top sets]. There is no

assertion that the same announcement necessarily maximizes the true

optimal comparison cost.



Let $W\(m,j\)$ be the worst announcement optimum as previously defined,

with the maximum over all feasible announcements and with the minimum in

each underlying comparison-tree problem attained. Define

$ J\(m,j\)= floor(frac(min(floor(m/8),j-r_(*)),12)) . $



#block[

#strong[Theorem 14.] For $m gt.eq 32$ and $2 lt.eq j lt.eq m$, let $C$ be

the actual exact worst-path optimum under the selected announcement

$r = r_(*)$. Then $ A_(r_(*)) thin 2^(j - 1 + J\(m,j\)) lt.eq 2^C . $

The same inequality holds with $W\(m,j\)$ in place of $C$. In

particular, writing $d_A$ for the least nonnegative integer with

$A_(r_(*)) lt.eq 2^(d_A)$, we have

$ W\(m,j\)gt.eq d_A + j - 1 + J\(m,j\). $ For $j gt.eq m\/4$, the

bonus simplifies to $J\(m,j\)= floor(m/96)$.



]

#block[

#emph[Proof.] Use the integer feasible-top-set potential of the

preceding weighted section, now with $j$ in place of the median rank. At

the empty transcript the potential equals $A_(r_(*)) 2^(j - 1)$. At a

correct terminal transcript it equals one; the argument identifying the

top set and requiring connectedness of its internal comparison graph

continues to apply for every lower-half rank.



The general weighted split proof uses the same pair-preserving

permutations fixing the touched labels. Its outside-label condition is

valid because $2 m - j gt.eq m$. The empty-pair parameter at the modal

announcement has the lower bound needed by that proof. In fact the modal

count formula gives $z = m - j + r_(*)$ at least its value at the

median. To see the monotonicity, the sequence $r_(*)\(j\)$ is

nondecreasing and increases by at most one when $j$ increases by one:

the numerator increment $2 j + 4$ is strictly less than $4 m + 6$ for

$j < m$. Consequently $m - j + r_(*)\(j\)$ is nonincreasing. The median

value is $floor((m+1)/4)$. Thus the existing double-count

estimates for the heavier child, including the fresh-query gain, hold at

every selected lower-half announcement in the stated range. In the

integer form of that argument, the heavier child keeps at least half the

potential at each comparison, and at a fresh qualifying comparison one

obtains the stronger inequality

\$9W\_{\\rm parent}\\leq16W\_{\\rm child}\$. There is no distributional

assumption about input orders.



The all-rank progress lemma counts new touched labels up to the minimum

of the threshold $floor(m/8)$ and the required terminal

progress $j - r_(*)$. A comparison touches at most two new labels,

yielding at least the integer number of fresh gains required by $J$.

Multiplying the split inequalities down an actual legal path, six such

gains yield more than a factor two because $9^6 > 2 dot.op 8^6$.

Grouping the fresh gains therefore yields

$ A_(r_(*)) 2^(j - 1) thin 2^(J\(m,j\)) lt.eq 2^(upright("path cost")) . $

The native adversary argument also proves legal path existence

throughout, so this is a lower bound on the maximum actual legal path

cost of the correct strategy. Taking an attained optimum proves the

first inequality, and taking the maximum over feasible announcements

proves the second. By the defining minimality of $d_A$, the logarithmic

integer form follows. Finally $r_(*) lt.eq floor(j/2)$, so

$j gt.eq m\/4$ implies $j - r_(*) gt.eq floor(m/8)$  the

bonus then equals

$floor(floor(m/8)/12) = floor(m/96)$.~◻



]

The finite counting, exact mode and tie, heavier-child argument,

progress, and the power-of-two lower bound are all verified in the

comparison-tree formalization. The native statements

`MatchingCount.DenseMode.mode_largest`, `mode_tie_exact`,

`legalSets_exact`, `mode_worst_bound`, and `mode_worst_log_lower` use

the actual legal orders and actual path costs. In particular the

exponent $mono("k.val")$ in the native inequality is the human $j - 1$.

This is an explicit finite lower bound; no additional asymptotic

estimate by Stirling's formula is asserted as a separately formalized

theorem.



= A stronger bound for algorithms that compare all pairs first

<sec:pair-first>

We next restrict the form of the strategy, not the input promise.

Specifically, consider correct algorithms whose initial $m$ queries

compare each of the known pairs, one time each, before making any

comparison between two different pairs. The order of these queries may

depend on the answers to earlier queries. The Lean theorem uses an

actual pair-only prefix run of length $m$, containing each pair and no

repeated pair, and a legal continuation. The result concerns the

restricted family, rather than the unrestricted optimum studied in the

preceding section.



#block[

#strong[Theorem 15.] Let the human rank be $j lt.eq m$, with $2 r + s = j$,

and suppose there is a complete pair-only prefix as above. For a correct

strategy with worst actual legal path cost at most $C$,

$ binom(m, r) binom(m - r, s) thin 2^(m + j - 1 - r) lt.eq 2^C . $ For

the median $j = m$ and the announcement

$r = floor((m+1)/4)$, if $m gt.eq 3$ and $m lt.eq 2^d$,

then $ C + d gt.eq 3 m - 1 + ⌊frac(m + 1, 4)⌋ . $



]

#block[

#emph[Proof.] Fix a feasible transcript of a complete pair-only prefix.

It determines the lower and upper label in every pair. For any choice of

$r$ complete pairs and $s$ singleton pairs, a compatible top set is now

uniquely determined: include both labels of each complete pair and only

its lower label in every singleton pair. Thus the number of compatible

top sets is $ K = binom(m, r) binom(m - r, s) . $ Every such choice is

realizable while respecting the prefix orientations. Place its selected

labels first in an order obeying their internal pair comparisons, then

place the other labels in an order obeying their comparisons. In a

singleton pair the selected lower label automatically precedes its

unselected partner. This construction realizes the stipulated

announcement as well as the complete fixed prefix.



Consider one of these sets $B$ and prune the remaining comparison

subtree to orders whose top set is $B$. As in the original leaf

argument, discard queries forced by the already imposed constraints.

Within the top set, the $r$ full pairs have already contributed $r$ pair

comparisons, and the resulting comparison graph has $j - r$ components.

The other comparisons in the prefix cannot connect two vertices of $B$.

To identify its largest element, every surviving terminal path must

connect these components. Otherwise an order of a different component of

the induced top-set constraints can be placed above the claimed largest

element, while preserving the top set, the prefix and all observed

comparisons. Thus at least $j - r - 1$ informative comparisons are

necessary in each restricted terminal path. A forced comparison does not

help this bound: an implied comparison between top-set vertices is

already supported by the current order constraints.



The trimmed binary tree is full on its nontrivial queries. Hence for

this $B$ there are at least $2^(j - 1 - r)$ terminal leaves. The top-set

recovery argument of the preceding sections makes these leaf families

disjoint for different $B$, giving at least $K 2^(j - 1 - r)$ terminal

leaves below the selected prefix. Each such leaf has total depth at most

$C$. The prefix already cost $m$, so the remaining binary tree has at

most $2^(C - m)$ legal leaves. Multiplying by $2^m$ proves the claimed

inequality.



For $j = m$, use the earlier verified dense-family estimate at

$r = floor((m+1)/4)$: $A_r 2^d gt.eq 2^(2 m)$, where

$A_r = K 2^(m - 2 r)$. Substitution into the prefix inequality gives

$ 2^C gt.eq A_r 2^(m + r - 1) $ and hence $C + d gt.eq 3 m - 1 + r$, as

claimed.~◻



]

The original native statements

`MatchingCount.PairPrefix.restricted_full_pair_bound` and

`restricted_median_bound` explicitly require the prefix run and

complete-pair condition; they are not assertions about all comparison

strategies. The growth of the restricted median lower bound is

$ \(13\/8\)n - O\(log n\), $ taking $d = ceil(log_2 m)$. It

does not prove that the unrestricted optimum has that lower bound; in

particular it does not settle the proportional-rank part of

Conjecture 7.3.



The seven-module all-rank increment and five-module pair-prefix

increment have independent native audits. The combined proof contains

167 native modules, retaining the earlier 155-module weighted median

proof. The exact immutable 167-source proof and verification manifest

are bound in the accompanying artifact.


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
additional nine strengthened full-pair modules, including independent
import, have 25 standard-axiom reports (17 in the independent import),
with two orientation controls and a rejected no-flip mutation. Adding
the six general lower-bound, two ordinary reversal and seven
group-screening modules gives the full development of 128 native source
modules, including eleven further linear-selection and endpoint modules
with 66 successful standard-axiom reports (36 independent); all audited
declarations use only standard Lean axioms or subsets thereof. Nine additional modules verify the dense-rank leaf lower bound (49 reports, 25 in the final independent import). Together with four separate modules on computing the announcement itself, the preceding proof project has 141 native modules. Fourteen further modules verify the weighted median adversary (78 reports, of which 43 are in the final independent import), giving 155 native modules in the preceding proof project. The seven all-rank and five restricted pair-prefix modules extend this to 167 native sources. Those four modules are not used as a selection-depth lower bound.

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
`full_pair_lower_reduction`, and the initial eight-key bound. The
strengthened native declarations are `full_pair_two_discard`,
`full_pair_strong_sandwich`, `full_pair_rank4_exact`, and
`eight_key_full_pairs_exact`\; the memoized compression verifies both
representative path cost and output correspondence under canonical query
orientation. Lean 4.38.0-rc2 and Mathlib are pinned; exact source and
artifact details accompany the proof.

The finite table reveals a distinction between a particular announced
count and its worst-case choice. The rank-two theorem establishes exact
one-comparison worst-announcement saving at that fixed rank. The
full-pair sandwich treats a particular announcement at general even
rank; the endpoint modulus additionally establishes vanishing relative
saving near the endpoints, and the weighted median adversary strengthens the lower bound at dense ranks, but these results still do not establish the required
uniformity in the target rank of Conjecture 7.3 of #cite(<qin>).

#bibliography("references.bib", title:"References", style:"ieee")
