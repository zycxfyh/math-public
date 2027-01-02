# One-edge nearest neighbor for the separation-query metric on recursive join/union graphs

[Original paper](https://arxiv.org/html/2603.09563v1), §2 and §3.2 Conjecture 1 · [Exact original-scope terminal](Q810Recursive.lean) · [Native qualification](NATIVE-PUBLIC-VERIFICATION.json).

For a finite labelled native simple graph G, assume a supplied finite-depth SplitCertificate: each leaf is empty or singleton, and each internal node is split into two nonempty complementary shores with either all crossing edges or none, with the children the actual induced graphs. If the label set contains two distinct vertices, [Q810.original_closest_on_recursive_family](Q810Recursive.lean) proves that a nearest distinct graph is attained by toggling one unordered edge. Every other unordered pair retains its adjacency. The statement compares against **all** distinct native simple graphs H on those same labels, not merely graphs with a supplied recursive certificate. It makes no claim about all minimizing neighbors.

The metric exactly counts differing unordered separation queries: choose increasing distinct endpoints and the retained vertex set containing both. Its complement is the conditioning set from the paper; native reachability in the induced retained graph is the negation of separation. This is the actual source metric, not a proxy graph-edit distance or supplied numerical recurrence.

## Incremental proof chain

1. [Query](Q810Query.lean) and [endpoint lower bound](Q810Endpoint.lean): native reachability, positive distance between unequal labelled graphs, monotone deletion and added-edge lower bounds.
2. [Restriction](Q810Restriction.lean) and [join internal exactness](Q810JoinInternal.lean): literal induced restriction, and distance under a common cross-complete split when the outside shore is unchanged.
3. [Cross-edge deletion geometry](Q810CrossClassify.lean): all actual mismatching queries after deleting one crossing edge are exactly two side-isolation classes.
4. [Cross-edge count](Q810CrossCount.lean): exact distance F(k_A)+F(k_B)−1, F(k)=2^k+k·2^(k−1) (natural-number convention), with k_A,k_B the respective same-shore nonneighbor counts excluding the designated endpoint. The two classes intersect at the unique pivot two-endpoint query.
5. [Union transport](Q810UnionTransport.lean): when **both** graphs have no crossing edge on a common split, the distance is d(G|A,H|A)·2^|Aᶜ| + d(G|Aᶜ,H|Aᶜ)·2^|A|. The cross-edge control shows why this hypothesis matters.
6. [Dominance](Q810Dominance.lean), [child caps](Q810Caps.lean), [actual toggle](Q810Toggle.lean) and [recursive minimum](Q810Recursive.lean): the local metric lemmas yield a recursive domination property and the genuine minimum among all distinct H. The two-distinct-label guard excludes the empty/singleton case; the proof also controls the invalid self-comparison guard.

The paper's prior Theorem 2 concerns chains. The recursive graph decomposition is classical. This proof does not establish equivalence with a separately defined cograph or P4-free predicate, cover arbitrary graphs, prove that every minimizer is one toggle, give an exact numerical nearest-distance recurrence or resolve the Bayesian-network Conjecture 2. It is a scoped positive result for Conjecture 1, not the whole conjecture.

## Verification and provenance

23 distinct accepted Lean source modules at the single pinned Lean 4.38.0-rc2 / Mathlib revision, 168 distinct named native-audited declarations (166 standard three axioms, two propext and Quot.sound only, zero sorry); the six stages contribute 12, 16, 16, 39, 30 and 55 audit names, including supporting lemmas and controls. Eleven deliberately false propositions were rejected in six native jobs with no failed proof object. The stage-6 seven named fixture controls are included in its 55 audit names. This is native evidence, not a claim of successful public-checkout Linux replay.

The exact [combined qualification](NATIVE-PUBLIC-VERIFICATION.json) binds all canonical sources and each phase's native evidence. The historical stage-1/2 receipts are sanitized projections of actual native logs and receipts (not raw logs); stage-3–6 public-safe receipts and target checks are copied exactly as archival evidence. All accepted source bytes appear once at this owner root. In original source-package manifests, inherited/ paths refer to these same canonical sources; README.md maps to archived README.txt and SHA256SUMS to NATIVE-PACKAGE-MANIFEST.txt. Failed examples and import-only target checks are archived as .lean.txt, never active. No Windows binaries, raw logs, credentials or abandoned diagnostic proof versions are distributed.

## Attribution notice

Independent AI-assisted mathematical proof construction and Lean formalization using pinned Lean and Mathlib. Credits [Harviainen, Parviainen and Sharma](https://arxiv.org/html/2603.09563v1), Section 2 and Section 3.2 Conjecture 1, including the prior chain theorem (Theorem 2), and [Corneil, Lerchs and Stewart Burlingham (1981)](https://doi.org/10.1016/0166-218X(81)90013-5) for the classical complement-reducible graph decomposition. The proof assumes the displayed recursive certificate rather than establishing its equivalence with general cographs or P4-free graphs. Source text from the paper is not reproduced. No first-discovery, priority or endorsement claim.
