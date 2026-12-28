#set page(paper:"a4",margin:(x:24mm,y:23mm), numbering:"1")
#set text(font:"Libertinus Serif",size:11pt)
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.")
#align(center)[#text(size:19pt,weight:"bold")[Exact small matching-count selection depths and rank-two comparison bounds]

#text(size:9pt)[29 December 2026 · Version 0.1]]
*Abstract.* Fix a perfect matching on $2m$ distinct unordered keys, and suppose that before comparing any keys one is told how many matched pairs lie entirely among the $k$ smallest keys. We determine the exact worst-case comparison depth with and without this announcement for every originally admissible rank and announcement on two, four and six keys. When $k=2$ and the announcement is one, the exact deterministic comparison count is $m$ for every $m>=2$; it remains $m$ for ordered top-two output. With announcement zero we prove a lower bound $2m-2$ and a reduction to second-element selection on $m$ keys. A classical tournament argument gives an $O(log m)$ worst-announcement saving at fixed rank two. The finite certificates, legal-path interpretation, exact announcement-one theorem and announcement-zero lower and reduction theorems are verified in Lean.

*Keywords:* comparison trees, deterministic selection, matching count, finite certificates.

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
comparisons without an announcement. Write $A_(k,r)\(2 m\)$ for the
analogous quantity conditional on a specified feasible announcement
$r$\; the worst announced optimum is
$ A_k\(2 m\)= max_(0 lt.eq r lt.eq floor(k/2)) A_(k,r)\(2 m\). $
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
$ A_(2,1)\(2 m\)= m . $ The least worst-case comparison count for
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
Its native consistency theorems also recover $A_(2,1)\(4\)= 2$ and
$A_(2,1)\(6\)= 3$ from the finite table.

= Announcement zero and the asymptotic rank-two slice
<announcement-zero-and-the-asymptotic-rank-two-slice>
When $k = 2\,r = 0$, the two smallest keys are in different matched
pairs. This promise has a different lower-bound mechanism.

#block[
#strong[Theorem 3]. #emph[For every $m gt.eq 2$,
$ 2 m - 2 lt.eq A_(2,0)\(2 m\)lt.eq 2 m + ceil(log_2 m) - 2 . $
The lower bound and a parametric reduction of the upper problem are
native Lean theorems. The stated numerical upper bound follows from the
classical tournament method for finding the second smallest key.]

]
#block[
#emph[Lower bound.] Label keys $0\,1\,dots.h\,2 m - 1$, with matched
pairs $\(0\,1\)\,\(2\,3\)\,dots.h$. Consider the legal baseline order
$ 0 < 2 < 1 < 3 < 4 < dots.h.c < 2 m - 1 . $ The first two keys lie in
distinct pairs; every correct tree must output key $2$.

For any label $x gt.eq 3$, remove $x$ from its baseline position and
insert it immediately after key $0$, preserving the relative order of
all other keys. The new second-smallest key is $x$, and the promise is
still satisfied because the only mate of key $0$ is key $1$. All changed
comparisons are those originally lost by $x$ (where the greater endpoint
on the baseline order is $x$). Unless $x$ loses a comparison in the
baseline trace, the two inputs follow the same trace, contradicting
correctness.

Swap the first two baseline keys $0\,2$. The resulting order is legal,
and changes the second-smallest key from $2$ to $0$. Only their pairwise
comparison can reverse, with losing key $2$ in the original order. Thus
key $2$ must also lose a comparison along the trace.

Consequently each key other than labels $0\,1$ must appear at least once
as the larger endpoint of a comparison along the baseline trace. A
strict comparison gives at most one such losing endpoint, so the trace
has at least $2 m - 2$ comparisons. The baseline is a legal input; this
proves the lower bound and also applies to any algorithm returning the
top two in sorted order by discarding the first output.~◻

]
#block[
#emph[Reduction and upper bound.] One comparison within every pair
identifies its smaller endpoint. Because the two smallest keys belong to
different pairs, both are among these $m$ smaller endpoints. Thus any
correct second-element selector on such an $m$-element set lifts to a
selector on the original keys by first making the $m$ pair comparisons.
The cost is $m$ plus the cost of that selector. This mechanism is
already implicit in the general pair-endpoint reduction of Qin and Sun
@qin, Proposition 7.4; its native realization is verified by lifting
comparison trees and proving that both required ranks are represented
among the pair minima.

For completeness, the tournament upper bound on $m$ distinct keys uses
$m - 1$ comparisons to find the minimum in a balanced binary knockout
tournament (allowing byes). The number of contestants directly losing to
the winner is at most $ceil(log_2 m)$, and the second smallest
must be one of them. Finding their minimum takes at most
$ceil(log_2 m) - 1$ further comparisons. Hence a second-element
selector on the $m$ pair minima uses at most
$m + ceil(log_2 m) - 2$ comparisons, proving the claimed
numerical upper bound.~◻

]
#block[
#strong[Theorem 4] (Fixed rank-two consequence). #emph[For $m gt.eq 2$,
$ 0 lt.eq U_2\(2 m\)- A_2\(2 m\)lt.eq ceil(log_2\(2 m\)) . $ In
particular the normalized saving tends to zero when rank is fixed at
two.]

]
#block[
#emph[Proof.] A conditional algorithm can ignore the oracle, so
$A_2 lt.eq U_2$. Since zero is a feasible announcement, the preceding
lower theorem gives $A_2 gt.eq 2 m - 2$. The same elementary tournament
construction on all $2 m$ keys gives
$U_2 lt.eq 2 m + ceil(log_2\(2 m\)) - 2$. Subtract to obtain the
assertion. This is a mathematical corollary of the native lower bound
and the elementary tournament argument, not a separately Lean-checked
asymptotic theorem.~◻

]
Thus the large saving under announcement one cannot force a large
worst-announcement saving at rank two. The exact cost for announcement
zero at arbitrary size remains undetermined here; the theorem proves a
sublinear worst-announcement saving for a single fixed rank, not
uniformly over growing ranks.

= Formal proof and reproducibility
<formal-proof-and-reproducibility>
The native model uses distinct labels represented by a finite type of
$2 m$ keys and injective position maps. The fixed pair partition, legal
orders, constraints, decision trees, actual comparison cost, and target
rank are explicit. The finite 54-module certificate development has 43
actual native axiom reports; the rank-two announcement-one theorem adds
six modules and ten reports; announcement zero adds four further modules
and twelve independent import audit reports, using only standard Lean
axioms or subsets thereof.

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
tree. The numerical tournament upper bound and fixed-rank asymptotic
corollary above are elementary mathematical deductions, not separately
formalized. Lean 4.38.0-rc2 and Mathlib are pinned; exact source and
artifact details accompany the proof.

The finite table reveals a distinction between a particular announced
count and its worst-case choice. The rank-two bounds establish sublinear
worst-announcement saving at that fixed rank but do not establish the
required uniformity in the target rank of Conjecture 7.3 of @qin.

#bibliography("references.bib",style:"ieee",title:"References")
