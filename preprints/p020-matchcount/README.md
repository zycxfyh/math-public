# Exact small matching-count comparison depths

Fix a perfect matching of 2m initially unordered distinct keys,
and ask for rank k, where 1 ≤ k ≤ m. Before any comparisons,
an oracle announces only r, the number of matched pairs entirely
among the k smallest keys. The algorithm can compare any two
keys.

Let the ordinary optimum be the least worst-case deterministic
comparison count without the announcement, and the conditional
optimum the analogous value after a specified feasible r.
The worst announced optimum is their maximum over feasible r.
The verified exact finite table is:

| n | k | Ordinary optimum | r=0 | r=1 | Worst announced optimum |
|---:|---:|---:|---:|---:|---:|
|2|1|1|1|—|1|
|4|1|3|3|—|3|
|4|2|4|3|2|3|
|6|1|5|5|—|5|
|6|2|7|6|3|6|
|6|3|8|5|7|7|

These exhaust the target ranks and feasible announcements for n=2,4,6.
The largest observed saving at these sizes, taking the worst
feasible announcement, is one comparison.

## Proof

The lower certificate uses comparison-state constraints, two valid
orders with different target keys, a remaining depth, and an
adverse continuation for every possible nonredundant comparison.
Every reference has a smaller remaining depth and earlier index.
A mathematical transport lemma permits injective label relabeling
only when it preserves the matching in the announced case.
Constant-outcome or redundant comparisons cannot evade the
lower bound, which is proved by induction on the tree itself.
All packed rows are decoded and checked by the native Lean
kernel under the general mathematical soundness theorem.

Upper witnesses are explicit comparison trees verified against
every permutation of the fixed key set. The proof uses an
injective native position map and checks exact pair counts and
the target key. A separate truncation theorem takes any tree
with feasible-path bound d and truncates all longer paths with
a fallback leaf; its result agrees on every feasible input.
This removes any artificial restriction to algorithms whose
infeasible branches are short, so the table measures the original
worst-case legal-path comparison cost.

## Sources and prior work

Chaoyang Qin and Xiaoming Sun,
[Improved Worst-Case Comparison Bounds for Deterministic Median Selection](https://arxiv.org/html/2612.41261v1)
(24 December 2026), Section 7.1, Conjecture 7.3, asks whether the
asymptotic per-key saving from the matching-count announcement
vanishes uniformly in the target rank. The authors already
give a median r=0 upper bound of 2m−1 and an information-based
heuristic. Ordinary deterministic selection has its own prior
comparison-bound literature. The finite exact announced-count
table and proofs of both upper and lower bounds are the scope
here; they do not settle the asymptotic conjecture or assert
priority.

## Formal proof

[Exact native table](../../lean/p020-matchcount/MatchTable.lean),
[lower certificate soundness](../../lean/p020-matchcount/MatchChecker.lean),
[upper complete verification](../../lean/p020-matchcount/MatchUpper.lean),
[legal-path truncation](../../lean/p020-matchcount/MatchDecisionPath.lean),
[independent native import](../../lean/p020-matchcount/AuditMatch.lean),
[replay](../../lean/p020-matchcount/README.md) and
[verification](../../lean/p020-matchcount/VERIFICATION.md).
Lean 4.38.0-rc2, source version 2026-12-28.


## Exact rank-two result for arbitrary matching size, announcement r=1

For every m≥2 in the original domain (2m distinct labeled keys,
a fixed perfect matching, target rank k=2), condition on announcement
r=1: the two smallest keys themselves form a matched pair.
The exact deterministic worst-case comparison count along feasible
input paths is **m**. The exact same comparison count suffices and is
necessary to return the two smallest keys in sorted order.
The native theorem also covers m=1, a boundary outside the paper's
original restriction k≤m, with one comparison.

An upper algorithm takes one representative per pair. Its minimum
identifies the matched pair containing the two smallest keys in m−1
comparisons; one final within-pair comparison returns the larger
(second-smallest) and also identifies the smaller. The native lower
bound works directly on a legal baseline path, using legal pair
moves and within-pair swaps with indistinguishable queried
comparisons. Redundant or infeasible branches cannot reduce the
needed worst feasible-path cost. The native consistency audit
recovers the previously verified r=1 cases n=4 and n=6.

This addresses one announcement for a fixed target rank. It does
not determine the worst feasible announcement (r=0 or 1), solve
general deterministic selection or Conjecture 7.3, or imply an
asymptotic saving. Qin and Sun's prior discussion of two-pair
examples and pair comparisons, Proposition 7.4 and the original
question are credited. No priority claim is made.

- [Exact actual feasible-path theorem](../../lean/p020-matchcount/MatchRankTwoLower.lean)
- [Matched-pair promise and moves](../../lean/p020-matchcount/MatchRankTwoPromise.lean)
- [Native upper algorithm](../../lean/p020-matchcount/MatchRankTwoUpper.lean)
- [Exact ordered top-two output](../../lean/p020-matchcount/MatchRankTwoOrdered.lean)
- [Independent native consistency and boundary audit](../../lean/p020-matchcount/AuditMatchRankTwo.lean)
- [Updated 60-module replay](../../lean/p020-matchcount/README.md) and
  [verification](../../lean/p020-matchcount/VERIFICATION.md).

All 54 previous proof files remain unchanged; six new source modules
were checked with the same pinned Lean and Mathlib, with ten actual
standard-axiom audit reports.

## Rank-two announcement r=0: lower bound and upper reduction

For m>=2, announcement r=0 means the first two keys belong to different matched pairs. Every correct comparison tree has a legal input path of cost at least 2m-2; the same lower bound holds for outputting the sorted first two keys. The proof uses legal alternatives to one fixed baseline order, forcing enough comparisons to distinguish swapped or inserted labels.

The native upper reduction first compares within every pair. The second smallest of the m distinct pair minima is then the second smallest original key under the announced promise. For any valid second-selection tree t on those m minima, the reduction constructs a correct original comparison tree of height at most m+smallHeight(t). These are actual native correctness and height statements. The numerical tournament upper bound and its asymptotic rank-two corollary follow by classical elementary selection arguments, not by a separately formalized tournament-height construction in this increment. Neither an exact r=0 count nor the exact worst over announcements nor the original uniform Conjecture 7.3 is claimed.

- [Native legal-path lower and ordered variant](../../lean/p020-matchcount/AuditMatchAnnZero.lean)
- [Actual upper reduction](../../lean/p020-matchcount/MatchAnnZeroUpper.lean)
- [Actual constructive lower proof](../../lean/p020-matchcount/MatchAnnZeroLower.lean)
- [Combined 64-module replay](../../lean/p020-matchcount/README.md) and [verification](../../lean/p020-matchcount/VERIFICATION.md).

## Technical preprint

[Version 0.1, 29 December 2026](v0.1/VERSION.md) -- [six-page AMS PDF](v0.1/paper.pdf), [LaTeX](v0.1/paper.tex), [alternate Typst](v0.1/paper.typ), [references](v0.1/references.bib). Includes the exact finite table, announcement-one theorem, announcement-zero native bounds/reduction, and the elementary mathematical tournament corollary (not separately formalized).

## Exact announcement-zero continuation

For m>=2 and target rank k=2 under announcement r=0, let d be the least integer with m<=2^d (ceil(log2 m)). The exact worst feasible-path comparison count for the original second-element selection output is **2m+d-2**. The accepted native `PathExact` theorem uses a new actual adversary lower bound and a balanced binary tournament upper proof. Native consistency checks give 3 comparisons for m=2 and 6 for m=3. Eleven additional modules, thirty accepted-build standard-axiom reports (including six independent final import checks), and the actual native source manifest accompany this result.

This supersedes the exact-r0 uncertainty in the preceding bound/reduction and v0.1 manuscript. The matching-count promise original uniform Conjecture 7.3 over all target ranks remains open. The ordered top-two r0 upper is a paper-level argument, not a new native ordered output theorem.

- [Exact native feasible-path theorem](../../lean/p020-matchcount/AuditMatchExactZero.lean) and [independent final import](../../lean/p020-matchcount/IndependentExactZeroAudit.lean)
- [Actual adversary lower](../../lean/p020-matchcount/MatchExactZeroForce.lean) and [balanced tournament upper](../../lean/p020-matchcount/MatchExactZeroTournamentProof.lean)
- [75-module pinned replay](../../lean/p020-matchcount/README.md) and [verification](../../lean/p020-matchcount/VERIFICATION.md).

## Exact ordered top-two continuation

The same exact bound 2m+ceil(log2 m)-2 at m>=2 under announcement zero now holds for native ordered first-and-second output, not only second-element selection. The theorem existentially constructs a correct native ordered tree with legal-path cost bounded by the expression, and excludes any uniformly strictly cheaper correct ordered tree; controls m=2 and 3 give 3 and 6. The ordered upper is no longer paper-only. This requires five new native modules and independent import; the previous exact second-selection proof is unchanged. The original uniform all-target-rank Conjecture 7.3 remains open.

- [Native ordered exact theorem](../../lean/p020-matchcount/AuditMatchExactOrdered.lean), [ordered construction](../../lean/p020-matchcount/MatchExactOrderedLift.lean), [independent final import](../../lean/p020-matchcount/IndependentExactOrderedAudit.lean)
- [80-module native replay](../../lean/p020-matchcount/README.md) and [verification](../../lean/p020-matchcount/VERIFICATION.md).

## Exact ordinary and worst-announcement selection at rank two

For m>=2 let d=ceil(log2 m). The original ordinary second-selection exact count is 2m+d-1. Together with both feasible announced counts (r=0: 2m+d-2, r=1: m), the native `worst_rank2_announcement_exact` proves the worst-announcement saving is **exactly one comparison** for every such m. The ordinary tournament result is classical and is not claimed as a new classical discovery; the native exact/legal-path proof and its combination with the announced results are the contribution.

## General full-pair announced selection sandwich

For r>0 and k=2r<=m, condition on announcement r (all top 2r keys fill exactly r matched pairs). If ordinary r-th selection among m representatives has exact legal-path comparison cost C, the actual conditional rank-k selection on 2m keys has worst legal-path cost V satisfying C+1<=V<=C+r. The upper selects representatives and compares within the r selected pairs; the lower uses a compressed tree and a necessary within-pair comparison, and native proof that every correct leaf fixes the top set. This does not claim equality for r>1. The concrete eight-key case m=4,r=2 has native bounds 5..6, not a determined optimum.

- [Ordinary/worst native exact theorem](../../lean/p020-matchcount/AuditOrdinaryRank2.lean), [independent import](../../lean/p020-matchcount/IndependentOrdinaryRank2.lean)
- [Native conditional full-pair sandwich](../../lean/p020-matchcount/AuditFullPair.lean), [independent import](../../lean/p020-matchcount/IndependentFullPair.lean)
- [Combined 93-module replay](../../lean/p020-matchcount/README.md) and [verification](../../lean/p020-matchcount/VERIFICATION.md).

The general uniform all-target-rank Conjecture 7.3 remains open.

[Version 0.2, 29 December 2026](v0.2/VERSION.md) -- [nine-page AMS PDF](v0.2/paper.pdf), [LaTeX](v0.2/paper.tex), [alternate Typst](v0.2/paper.typ), [references](v0.2/references.bib). Adds exact native ordinary rank-two cost and worst-announcement saving one, exact ordered announcement-zero, and the conditional full-pair sandwich (not a general exact cost). Version 0.1 is retained.

## Strengthened full-pair result

For r>=2, k=2r<=m, if ordinary rank-r selection on the m representatives has exact worst feasible-path cost C, the original announced full-pair selection cost lies in [C+2,C+r]. This strengthens the earlier lower C+1. For r=2 (rank four) the interval is exact C+2; the eight-key instance has exact cost six. For r>=3, general exactness is not claimed. [Native strengthened proof](../../lean/p020-matchcount/MatchFullStrong.lean) and [independent exact rank-four result and controls](../../lean/p020-matchcount/IndependentStrong.lean).

- [Exact small matching-count selection depths and rank-two comparison bounds, v0.3 (PDF)](v0.3/paper.pdf) · [version and sources](v0.3/VERSION.md).

## General worst-announcement lower bound and penultimate exact value

For rank 1 <= k < 2m in the extended native model (in particular all original k <= m), there exists the feasible announcement r=floor((k-1)/2) such that every correct native tree has a legal path of comparison cost at least 2m-1 for odd k, and 2m-2 for even k. The native even-star certificate gives a single legal query word of length 2m-2; it is not a minimax upper bound. General conjecture and uniform upper remain open.

Outside the original lower-half rank range when m >= 2, native ordinary rank reversal and the unique penultimate announcement m-1 for m>=2: with d the least exponent m<=2^d, both the ordinary and uniquely announced second-largest (penultimate) selection have exact cost 2m+d-1, so saving is zero. The generic ordinary reversal is classical; arbitrary matching-announcement reversal is not claimed. Four-key exact 4 and crossed announcement orientation negative controls.

[Native general lower and star audit](../../lean/p020-matchcount/IndependentGeneral.lean) and [reversal/penultimate final audit](../../lean/p020-matchcount/IndependentReversal.lean).

## Conditional group-screening ordinary upper bound

For a partition of n labels into g nonempty disjoint groups covering all labels, each of size at most b, with 1<=k<=g and k<=n, a certified rank-k selector of cost C on the g group minima and certified rank-k selectors of cost D on restricted candidate sets of sizes s in [k,k*b] yield a genuine ordinary comparison tree of cost at most n-g+C+D. The k smallest keys all lie in the union of the k groups with smallest minima; the lifted comparison tree implements both selectors using actual labels. The interval-block result is conditional on an explicit LinearSelection L hypothesis and gives n-g+L*g+L*(k*b). The original unannounced comparison-tree interface is verified (extended ranks k<=2m, in particular the paper original k<=m). No unconditional BFPRT linear selection construction or general Conjecture 7.3 solution is claimed.

[Actual group-screening comparison tree](../../lean/p020-matchcount/MatchGroupCompose.lean), [linear-screening hypothesis and original interface](../../lean/p020-matchcount/MatchIntervalScreen.lean), [independent checks and hidden-index/wrong-group negatives](../../lean/p020-matchcount/IndependentGroupScreen.lean).

- [Exact small matching-count selection depths and rank-two comparison bounds, v0.4 (PDF)](v0.4/paper.pdf) · [version and sources](v0.4/VERSION.md).

## Actual linear comparison selection and sparse-endpoint asymptotic subdomain

The native LinearSelection 100 theorem constructs an actual ordinary comparison tree with worst cost at most 100 n for every n and every positive rank at most n. It proves the median-of-five selection recurrence (small n<=120 handled by sorting; strong induction for n>120), discharges the previously explicit linear-selection hypothesis, and gives actual unconditional interval screening. For n=2m and extended nonfull rank 1<=k<n (including all original lower-half ranks k<=m), set j=min(k,n-k+1), let C be the ordinary exact worst legal-path optimum and W the maximum optimum over feasible actual pair-count announcements. Native worst_exact_exists proves these integer optima exist and W<=C. For every positive integer M with 160000*M^2*j<=n, endpoint_worst_modulus proves W<=C and M*(C-W)<=n, with endpoint_modulus_exists proving the same non-vacuously. Consequently for sequences j=o(n), (C-W)/n tends to zero; using the prior native nonfull-rank lower bound W>=n-2 gives (C-W)/C ->0. This real-valued limit is a mathematical consequence of the integer modulus, not a separate Lean limit declaration. Original low-end rank k=o(n) is covered, positive-proportion ranks and the full uniform Conjecture 7.3 remain open. Actual integer controls include rank61 n121, and n640000 k1 M2; these instantiate the recursive theorem without exhaustive giant comparison-tree enumeration.

[Linear selection and unconditional interval screening](../../lean/p020-matchcount/MatchLinearTerminal.lean), [endpoint integer modulus](../../lean/p020-matchcount/MatchEndpointEpsilon.lean), [exact worst feasible optimum existence and modulus](../../lean/p020-matchcount/MatchWorstExact.lean), [independent controls](../../lean/p020-matchcount/IndependentLinear.lean).

Classical prior: Blum, Floyd, Pratt, Rivest and Tarjan, [Time bounds for selection](https://doi.org/10.1016/S0022-0000(73)80033-9), JCSS 7 (1973), 448-461, established linear comparison selection. The native constant-100 median-of-five verification is not a claim of discovering the classical algorithm or improving its known constants. The endpoint application is the specific scoped result.

- [Exact small matching-count selection depths and rank-two comparison bounds, v0.5 (PDF)](v0.5/paper.pdf) · [version and sources](v0.5/VERSION.md).

## Dense-rank annotation-computation lower bound

For each positive integer q, n=4q and median target k=2q (the paper original lower-half boundary), an arbitrary binary comparison tree with output the exact original pairCount matching announcement, correct for every injective order, must make at least q comparisons on an explicit input with announcement zero. The same lower bound holds for an arbitrary Boolean-output tree correct for testing whether the exact count is zero. The all-zero-bit order and one-flipped-bit orders have original counts 0 and 1; each query can distinguish at most one bit flip, so the baseline execution needs q distinct sensitive charges. The actual eight-key controls verify the scope. This is a linear lower bound for computing the annotation, or deciding its vanishing, when it is not supplied. It is not a lower bound for the promised rank-selection comparison gap, not a refutation of Conjecture 7.3, and not an obstruction to all possible selection algorithms with the promise. Positive-proportion-rank promised selection remains open.

[Native pair-count and zero-test lower bounds](../../lean/p020-matchcount/MatchDenseLower.lean), [query sensitivity](../../lean/p020-matchcount/MatchDenseSensitivity.lean), [independent controls](../../lean/p020-matchcount/IndependentDense.lean). This subsequent source-only increment is separate from the version 0.5 manuscript.

## Promised dense-rank lower bound

For the original matching-count selection model, let n=2m, human target rank k and supplied announcement r, with s nonnegative and 2r+s=k. Every correct binary comparison tree having actual query cost at most C on all legal injective inputs satisfies choose(m,r)*choose(m-r,s)*2^s*2^(k-1) <= 2^C. Legal leaves determine the exact first-k key set; for each such set the actual trimmed tree needs at least 2^(k-1) reachable leaves. Explicit labelled pair/singleton tags encode disjoint legal sets, each realized by an injective order. This is a comparison lower bound under the supplied promise, distinct from the earlier obstruction to computing the promise itself. For m>=3, original median k=m, r=floor((m+1)/4), and d the least natural exponent with m<=2^d, the selected announcement's attained exact optimum is at least 3m-1-d. The native arithmetic proof uses a four-residue induction, not a bounded search. A feasible selected announcement and the attained worst-announcement optimum W are established; W>=3m-1-d and W is no larger than the attained ordinary optimum. At eight keys, human rank four and announcement one, the exact optimum exists and is at least nine; this is not a claim that nine comparisons suffice. Six-key consistency and a forced self-query/pruning control are independently checked. In particular the median lower bound is 1.5n-O(log n), not an exact median cost or a resolution of the positive-proportion-rank asymptotic conjecture.

[Native combinatorial bound](../../lean/p020-matchcount/MatchLeafCount.lean), [median bound](../../lean/p020-matchcount/MatchLeafTerminal.lean), [attained worst optimum](../../lean/p020-matchcount/IndependentDenseLeaf.lean), and [final independent audit](../../lean/p020-matchcount/AuditDenseLeafFinal.lean). This later source increment is separate from the version 0.5 manuscript.

- [Exact matching-count selection depths, endpoint bounds and a dense-rank lower bound, v0.6 (PDF)](v0.6/paper.pdf) · [version and sources](v0.6/VERSION.md).

## Weighted median lower bound

For the original matching-count selection problem, let n=2m, m>=32, human median rank k=m, selected feasible announcement r=floor((m+1)/4), and d the least natural exponent satisfying m<=2^d. The selected announced exact comparison optimum A satisfies A+d>=3m-1+floor(m/96). The attained worst-announcement optimum W satisfies W>=3m-1-d+floor(m/96), and there exist exact ordinary and worst-announcement optima with W<=C (ordinary). The native proof weights feasible top sets by the number of connected components of their comparison graph, uses permutation symmetry and finite double counting for comparisons touching a fresh matching pair, and obtains an explicit legal adversary path with potential gain factor 9/8 relative to binary halving on enough such comparisons. Its arithmetic gain and threshold lemmas are uniform in m, not an enumeration of comparison trees at large n. The m=96 (n=192), rank96, announcement24 exact optimum exists and is at least 281; the value 280 for that exact optimum is explicitly excluded, not a claim that 281 comparisons suffice. This strengthens the previous dense-rank lower bound by a linear term and makes no assertion that the ordinary versus worst-announced relative gap vanishes or stays positive at proportional ranks. General Conjecture 7.3 remains open.

[Fresh-comparison gain](../../lean/p020-matchcount/MatchWeightGain.lean), [actual adversary path](../../lean/p020-matchcount/MatchWeightPath.lean), [weighted median bound and attained optima](../../lean/p020-matchcount/MatchWeightTerminal.lean), and [independent audit](../../lean/p020-matchcount/AuditWeightFinal.lean). This subsequent source increment is separate from the version 0.6 manuscript.

- [Exact matching-count selection depths, endpoint bounds and a dense-rank lower bound, v0.7 (PDF)](v0.7/paper.pdf) · [version and sources](v0.7/VERSION.md).

## Legal-set count mode and weighted lower bound for original ranks

For the original matching-count selection ranks 1<=j<=m on n=2m distinct keys with a fixed matching, the actual number of legal first-j sets with announcement r (0<=2r<=j) is A(m,j,r)=choose(m,r)*choose(m-r,j-2r)*2^(j-2r). The largest maximizer of this count is r*=floor((j+1)(j+2)/(4m+6)); the only other maximizing r is the feasible r*−1, precisely in the divisibility case (j+1)(j+2) divisible by 4m+6. This is a maximizer of top-set count, not a claim of maximizing actual conditional comparison complexity. For m>=32 and 2<=j<=m, define J=floor(min(floor(m/8),j−r*)/12). The native weighted legal-path argument proves A(m,j,r*)*2^(j−1+J)<=2^C for any correct comparison tree at this feasible announcement with worst legal cost C. In particular the same inequality holds with C replaced by the attained worst-announcement optimum W. If d is the least natural exponent satisfying A(m,j,r*)<=2^d, then W>=d+j−1+J; attained ordinary and worst-announcement optima exist with W no larger than ordinary. If m<=4j, J=floor(m/96). The proof uses exact adjacent count ratios, bijective native tag encoding and the bound on touched matching pairs at every correct leaf, then a parameterized actual weighted adversary. Finite count controls include the two tied maxima for m=6,j=4, and mode/bonus at m=96,j=24. The earlier weighted median bound remains in the same artifact; this extension is an exact integer inequality on all original lower-half ranks j>=2, not any claim about asymptotic Stirling bounds, the actual worst announcement maximizing comparison cost, exact optimal general rank depths, or the general relative-gap Conjecture 7.3.

[Exact mode and tie criterion](../../lean/p020-matchcount/MatchCountMode.lean), [native top-set count](../../lean/p020-matchcount/MatchCountModeExact.lean), [weighted original-rank inequality](../../lean/p020-matchcount/MatchWeightGeneralTerminal.lean), and [independent audit](../../lean/p020-matchcount/AuditAllRankWeighted.lean). This subsequent source increment is separate from the version 0.7 manuscript.

## Restricted complete pair-comparison prefix

Restricted complete pair-comparison prefix. In the original matching-count selection problem with n=2m distinct keys in fixed unordered pairs, human rank j=k.val+1<=m and announcement r with 2r+s=j, assume a correct announced comparison tree admits a witnessed initial path of m pair-only comparisons, each comparing the two distinct keys of a previously untouched pair, reaching a complete oriented-pair state consistent with an injective order. For any uniform legal-path upper cost C of that tree, the actual native bound is choose(m,r)*choose(m-r,s)*2^(m+j-1-r)<=2^C. The proof uses an exact feasibility equivalence for legal selected sets in a feasible native state; compatible oriented pair categories give an explicit injective subfamily of size choose(m,r)*choose(m-r,s), and merge components of the chosen set give the common potential weight 2^(j-1-r). Native suffix potential halving yields a legal completion, and the witnessed prefix contributes exactly m actual comparisons. Thus at median j=m>=3, r=floor((m+1)/4), for any natural d with m<=2^d, C+d>=3m-1+r. This applies to trees admitting that complete realizable prefix, not arbitrary comparison trees that interleave pair and cross-pair comparisons, and not an unconditional minimax or Conjecture 7.3 result. The prior unrestricted all-rank weighted lower bound remains separate.

[Feasible state](../../lean/p020-matchcount/MatchPairPrefixState.lean), [weighted compatible pair categories](../../lean/p020-matchcount/MatchPairPrefixCount.lean), [path cost bridge](../../lean/p020-matchcount/MatchPairPrefixPath.lean), [restricted median specialization](../../lean/p020-matchcount/MatchPairPrefixMedian.lean), [independent native audit](../../lean/p020-matchcount/AuditPairPrefix.lean). Separate from the existing v0.7 manuscript.

- [Exact matching-count selection depths, endpoint bounds and a dense-rank lower bound, v0.8 (PDF)](v0.8/paper.pdf) · [version and sources](v0.8/VERSION.md).
