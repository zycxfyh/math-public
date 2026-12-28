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
