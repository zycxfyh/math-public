# Attribution and licensing

The organizational layout takes cues from [OpenAI/math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15)
(Apache-2.0); neither its code nor its manuscripts or traces are redistributed.

The experiment cards use Kazuhiko Arase’s
[QR Code Generator for JavaScript 2.0.4](https://github.com/kazuhikoarase/qrcode-generator/blob/83b7e8fe3fddd3b0368dbafd6ce56995bd25e3c8/js/dist/qrcode.js).
The unmodified browser library is distributed with its
[MIT license](licenses/qrcode-generator-MIT.txt).

The normal (6,5) development uses Tyler B. Hughes's
[RunGameZ](https://github.com/mathdiscoveries/run-game-on-the-integers/tree/6a5ced7edf8e6040d5bdf36c3a82533d00639279)
under Apache-2.0. The upstream repository is fetched separately at the
specified revision and is not vendored. The new
[Normal65SmallAdapter.lean](lean/hughes-normal65-onset/RunGameZ/Normal65SmallAdapter.lean)
adapts the original finite three-valued certificate layout: the file
retains the original copyright notice, and the adaptation changes the
normal-play terminal/exhaustion guards and proves their corresponding
soundness. The applicable original notices and the
[Apache-2.0 license text](licenses/Apache-2.0.txt) remain in effect.
The copy of the license is byte-identical to the pinned upstream LICENSE.
Mathlib and Lean are separately fetched public dependencies; their
respective license and notice terms apply.

The newly authored proof sources and notes are publicly
viewable here for mathematical review. No blanket redistribution
license is granted for independently authored material by this notice.
This does not limit permissions that already apply to the upstream
Apache-2.0 material. Cited papers are linked, not reproduced.

The NCI proofs are separately authored Lean formalizations of mathematical definitions and prior research by Amarilli, Monet, Suciu and Wilhelm (linked in the research note). No paper text, external proof repository or Mathlib source is vendored. The height-three source uses Lean core; height four uses the pinned public Mathlib dependency. No additional redistribution license is granted for newly authored work.

The Erdős #934 development uses native Mathlib graph and finite-abelian-group definitions, with references to the original problem, the pinned Google DeepMind Formal Conjectures statement (Apache-2.0), and Cambie et al. No external source file or article is redistributed.

The nine-prime Zelinsky development cites Joshua Zelinsky and Mittal–Newton, including the pinned prior formalization. The latter repository has no explicit license identified; it is linked, not vendored. The new proof sources use native Lean and Mathlib definitions.

The faithful-trace development cites Matthew Weaver, Faber, and Pérez–R.G. for the original question and established trace-conductor results. It implements the original statements with separately authored native Mathlib proofs; no paper or external library source is copied.

The IMM localization development references the original definitions and Problem 9.2 of Leoreanu-Fotea and Cumpăratu. The native source is independently authored; the paper is linked, not republished. No external proof source is vendored. The arbitrary-rank increment uses the same original definitions and separately authored native hyperplane, quotient and localization proofs.

The quadratic plenary-map result cites Piontkovski and Zitan and the
related work of Furter and Maubach. The new Lean development is
separately authored and the papers are linked, not reproduced.

The four-cube cover development cites Johnston, the Alon-Furedi
missing-point theorem, and Aaronson et al. The mathematical proof,
finite witness discovery and Lean certification are separately
authored; external articles and ancillary code are linked, not copied.

The vertex-deletion matching development refers to Xiaoling He's
results and the Lovasz-Plummer conjecture. The Lean graph proofs use
native Mathlib. The original article is linked, not reproduced;
no external source tree or proof data is vendored.

The logical definitions `Erdos962Prop` and `k` in
[Original962.lean](lean/erdos962-finite/Original962.lean)
adapt the corresponding two definitions in the pinned
[Formal Conjectures #962 source](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/962.lean).
Copyright 2026 The Formal Conjectures Authors. Licensed under the
Apache License, Version 2.0; a byte-exact copy of the upstream
[LICENSE](licenses/FormalConjectures-Apache-2.0.txt) is included.
The adapted source changes the namespace, numeral type annotation
and greatest-predicate expression, with a new finite proof bridge;
the upstream conjecture and unproved placeholder are not
redistributed. The original copyright and applicable license terms
are retained here for the byte-exact proof source.

The logical prime-factor criterion `OfficialPowerful` in
[NthBridge.lean](lean/erdos938-finite/NthBridge.lean)
adapts the pinned
[Formal Conjectures Full predicate](https://github.com/google-deepmind/formal-conjectures/blob/fd5c0ab5d1a77c2dfc6bd1102e40a350e6a02965/FormalConjecturesForMathlib/Data/Nat/Full.lean)
to the exponent two, with a local namespace and new equivalence and
ordering proofs. The
[pinned problem statement](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/938.lean)
is linked, not reproduced. Copyright 2025 The Formal Conjectures
Authors. Applicable Apache-2.0 terms and the exact
[LICENSE text](licenses/FormalConjectures-Apache-2.0.txt) remain.
No external article or library tree is redistributed.

The prescribed-odd-degree tree development uses the pinned
[OreOddTrees upstream source](https://github.com/ZackaryLoevseth/prescribed-odd-vertices-lean/tree/f22bd4e2e50ad8d8960b8489687caab82c13e7f5)
by Zackary Loevseth under Apache-2.0. The upstream is fetched
separately by Lake. The adapted source MathResearch/Stuck.lean
retains its SPDX notice and description of modifications.
See the [exact upstream license](lean/wang-wu-ore-trees/LICENSE.upstream)
and [original attribution](lean/wang-wu-ore-trees/NOTICE.md).
Other external papers and proofs are linked, not reproduced.

The uniform and heterogeneous higher-connectivity clique-isolation proofs refer to Xiao and
Zhang, Cao, An and Wu, and Zhang, Wang and Xu. The Lean construction
is separately authored using native Mathlib graph semantics;
papers and external sources are linked, not reproduced.

The five- and six-symbol Ulam anticode proofs cite Sun, Zhao and Ge for the
original problem and their five-symbol Example 2 size-eighteen construction,
and Devlin and Douhovnikoff for prior unrestricted bounds. The new
Lean proof and certificate are separately authored; mathematical
definitions and the known witness are attributed, and the articles
are linked rather than republished.

The fixed binary split IMM development is a separate native Lean
classification referring to Leoreanu-Fotea and Cumpăratu's
Theorem 6.12, Proposition 6.20, Corollary 6.21 and Problem 9.1.
Their dimension pairs and prior examples are attributed; the
paper and external source are linked, not republished.

The matching-count comparison-depth development refers to Qin
and Sun's original Conjecture 7.3 and prior r=0 upper bound.
The exact finite decision-tree, certificate soundness, and arbitrary-size rank-two announced-pair
proofs are separately authored; the article and its ancillary
code are linked, not republished.

Wild-matching Ramsey stability proofs are separate original native Lean formulations referring to Crawford et al., arXiv:2612.40025v1, and the earlier triangle-specific result of Henry Chan Jung (DOI 10.5281/zenodo.25630507, accessible author abstract). Both sources are linked, not republished. Mathlib is obtained at the precise upstream pin; no third-party source tree is copied.

The rank-five square-zero ideal development refers to Dmitri Piontkovski and Fouad Zitan, arXiv:2612.40145v1, Question 5.13 and Definitions 2.1-2.2. The accepted Lean sources are separately authored original formulations. The source paper and prior works are linked only, not republished; Mathlib remains the separately obtained exact upstream pin.

The literal P-free semantic development refers to Svenja Huntemann, Tomasz Maciosowski and Rebecca Milley, arXiv:2612.41240v1, literal definition in Section 1 and Open Problem 4.1. The authors' CGT Lean project is linked at commit f15d805f1910137247fa98132d719d5411622bf3 (Apache-2.0); no upstream source or article is redistributed, and that upstream project is not built in this artifact. The two generic semantic Lean sources are separately authored; only pinned Mathlib is required.

The Abelian Cayley orientation development refers to Jionghua Chang, Peter Dankelmann, Sonwabile Mafunda and Yuwan Zhang, arXiv:2612.40225v1 Section 6. Five separately authored research sources use exact unmodified Apache-2.0 dependencies: [CSLib b4c4db6e49352b4aafc625fd2a1e793002aca4dd](https://github.com/leanprover/cslib/tree/b4c4db6e49352b4aafc625fd2a1e793002aca4dd), [CSLib Frontier 57deffba5aa1438aa6968467c097315681bf5033](https://github.com/cslib-community/cslib-frontier/tree/57deffba5aa1438aa6968467c097315681bf5033) (including its native Kneser inequality), two official Mathlib cache-source modules at b7808c32e98265187e4a9da8ff7380cebbf94efc. See [CSLib license](lean/p059-abelian-cayley/Cslib-LICENSE), [Frontier license](lean/p059-abelian-cayley/CslibFrontier-LICENSE), [exact upstream Frontier NOTICE](lean/p059-abelian-cayley/CslibFrontier-NOTICE), and [Mathlib license](lean/p059-abelian-cayley/Mathlib-LICENSE). Copyright notices retained; independently verified all ten source and three license bytes against pinned upstream raw files. These dependencies are not original research modules; no complete library trees or article redistributed.

The connected six-edge partition development refers to János Barát, Zoltán L. Blázsik, Edita Máčajová and Ján Mazák, arXiv:2612.40746v1 Section 6 (original replacement and necessary condition), and links Farzan Ahmed Hossain's later externally reported counterexamples. Both sources are linked only, not redistributed or independently replayed. The nine qualified Lean modules are separately authored, using separately obtained exact pinned Mathlib.

The separate connected-edge-partition threshold development is a derivative of [MIT-licensed solved-conjectures commit 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16](https://github.com/1337isnot1337/solved-conjectures/tree/27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16/lean/Conjectures/ConnectedEdgePartitions), original construction by Claude and Cinna Davis (27 Dec 2026) and original Lean proof contributed by Farzan Ahmed Hossain with Claude Opus 5.6 (PR #3728). Four source files unchanged, two modified with exact [patch](lean/p070-connected-six/threshold2008/PATCH.diff), one new audit. [Original MIT license](lean/p070-connected-six/threshold2008/LICENSE), [complete provenance](lean/p070-connected-six/threshold2008/UPSTREAM_PROVENANCE.md) and upstream digests retained. Exact raw upstream files independently checked; no paper or other source tree redistributed. Credit is for the specific improved threshold and mathematical increment, not the first conjecture refutation.

The bipartite balanced-partition research refers to Jiaao Li, Xinyuan Li, Yan Wang and Zhouningxin Wang, arXiv:2612.40887v1 Problem 1.5, and Shufei Wu, arXiv:2610.25902v1 prior triangle-free bisection results. Both articles are linked only, not republished or reproduced as source text. Nine separately authored native Lean modules and the small comparison script are original proof development; exact Mathlib dependency obtained from upstream.

The [subsequent threshold1204 version](lean/p070-connected-six/threshold1204/README.md) retains the same MIT license and attribution, with [exact incremental patch from threshold2008](lean/p070-connected-six/threshold1204/PATCH-FROM-2008.diff), [prior patch from upstream](lean/p070-connected-six/threshold1204/prior2008-PATCH.diff) and [prior attribution](lean/p070-connected-six/threshold1204/prior2008-UPSTREAM_PROVENANCE.md). Four Lean sources unchanged from the already published threshold2008, three revised, four newly checked dependent modules; no claim of first refutation or optimum.

The [threshold936 version](lean/p070-connected-six/threshold936/README.md) retains the original MIT license and attribution, [exact incremental patch from threshold1204](lean/p070-connected-six/threshold936/PATCH-FROM-1204.diff) and both previously published patches. Four byte-identical prior Lean sources, three revised, four actual rechecks; no first refutation or optimum claim.

The [threshold802 version](lean/p070-connected-six/threshold802/README.md) retains the original MIT license and attribution, [exact incremental patch from threshold936](lean/p070-connected-six/threshold802/PATCH-FROM-936.diff), and all prior patches. Eleven versioned Lean files, four byte-identical prior sources, three revised and four additional, eight actual rechecks; no first refutation or optimum claim.

The [threshold648-mod3 separate refinement](lean/p070-connected-six/threshold648-mod3/README.md) preserves the original MIT license and attribution at the unchanged upstream pin, with [exact incremental 802-to-648-mod3 patch](lean/p070-connected-six/threshold648-mod3/PATCH-802-TO-648-MOD3.diff) and earlier immutable patch chain. This is only for s divisible by three, not a new uniform threshold.

The [threshold658 separate uniform version](lean/p070-connected-six/threshold658/README.md) preserves the original MIT license and attribution, [exact incremental 648-mod3-to-658 patch](lean/p070-connected-six/threshold658/PATCH-648-MOD3-TO-658.diff) and prior immutable versions. Twelve physical version sources, seven byte-identical prior sources, five revised, ten actual checks plus two reused earlier objects not counted as new checks. No optimality claim.

The [threshold579 separate uniform version](lean/p070-connected-six/threshold579/README.md) preserves upstream MIT and exact attribution, with [precise changed/added source patch from 658](lean/p070-connected-six/threshold579/PATCH-658-TO-579.diff) and immutable prior versions. The separate projection omits two obsolete files; nine actual checks, two inherited independent objects. No optimality claim.

The [threshold537 separate version](lean/p070-connected-six/threshold537/README.md) retains original MIT attribution and the exact prior Georges-Kelmans graph provenance. Five independent Georges objects and EdgeGraph are reused; nine native new or affected modules checked, 62 independent axiom reports. No threshold optimality or novelty of the underlying prior graph is claimed.

The first-nonzero half coding development is a separately authored original standalone mathematical definition and native Lean proof. Its prior literature links concern Lipschitz invariant embeddings, not a copied source program. Only the new mathematical source and necessary proof metadata are released; Lean and Mathlib are separately fetched public dependencies and retain their own terms. The existing notice grants no blanket redistribution license for the new independently authored material.

The all-shore finite real-power increment (k>=3, p>=5/2, no size cutoff) preserves the Li et al. Problem 1.5 attribution, the other-owner earlier three-part formula at commit 9f470dc2b3a95d6a3367e70ab9db2c97a5f6d0f0, and the prior exact native proof dependency pins. Only five new accepted independently authored Lean sources and necessary scope/replay evidence are projected. Not a claim about the full unrestricted triangle-free maximization problem or priority.

The sharp uniform exponent increment preserves the Li et al. Problem 1.5 attribution and all prior native work, including the earlier all-shore-five-halves theorem and other-owner three-part formula. Only two new independently authored accepted Lean sources and scoped replay/qualification evidence are projected. The result concerns the particular fixed complete bipartite all-shore formula rather than full unrestricted triangle-free maximization or priority.

The conditional punctured-cover extension imports Mathlib.Topology.Covering.Basic from immutable Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679 (Apache-2.0). Eight necessary upstream dependency sources were used byte-identically and compiled in an isolated overlay; upstream source URLs and source/object hashes are recorded in the qualification. No upstream files or generated objects are redistributed in this source-only increment. Original encoder provenance and prior proof credit remain unchanged.

The all-size global shore argmax increment preserves Li et al. Problem 1.5 attribution, prior saturation, all-shore-five-halves and earlier other-owner mathematical work. It publishes four independently authored accepted Lean sources and scoped evidence only. It does not change the earlier manuscript or assert unrestricted triangle-free maximization, arbitrary-real executable complexity or new priority.

The finite-grid obstruction is a new independently authored standalone mathematical increment, restricted to the original fixed-length coding hypotheses (simultaneous row exchange, column sums, onto and two-sided quotient-L1 bounds), with an actual one-column positive control. The same catalogue update restores 55 earlier accepted declaration metadata entries across existing research families from their immutable published source and historical accepted axiom reports; those are not 55 new proofs or a historical kernel replay. No private source project, rejected code, raw logs or compiled objects are published.

The all-exponent global shore argmax increment preserves Li et al. Problem 1.5 attribution, the existing exact one-exception row proof and prior high-exponent source. Four new independently authored accepted Lean sources and scoped evidence only. It does not change v0.8, assert unrestricted triangle-free maximization, claim executable arbitrary-real complexity or establish priority.

The sharp integer forward-constant result is a new independently authored standalone coding increment based on the earlier native original two-sided obstruction. Only five actually accepted sources and scoped qualification evidence are projected, preserving prior sources and prior note versions. No reverse-only existence, arbitrary-real multiplier formalization or priority claim.

The finite cut-defect increment credits Li et al. arXiv:2612.40887v1, Section 7.2, for random quota averaging and asymptotic cut stability. Five newly authored accepted Lean sources and scoped provenance only; no new blanket license, no optional eq.20 bridge or general triangle-free theorem. Earlier manuscripts unchanged.

The independently authored reverse-only coding and dimension-two sharp integer inverse-constant increments use earlier native orbit, forward-code and original two-sided obstruction sources; only nine accepted project Lean sources and scoped qualification data are projected. No universal higher-dimensional inverse optimum, general real-valued multiplier, or priority claim. Earlier manuscript and immutable archive versions unchanged.

The sparse-cut increment credits Li et al. arXiv:2612.40887v1 Section 7.2 and Eq.20 for earlier random-quota averaging and factor-two cut estimate. Four new independently authored accepted Lean sources and scoped provenance only; no universal triangle-free theorem or existence of a suitable cut claim, no change to earlier papers.

The independently authored real-constant and fixed-map reverse-six increments use earlier native exact coding, forward and reverse proofs; only nine accepted project sources and scoped qualification data are projected. No universal higher-dimensional inverse optimum, different metric, or priority claim. Earlier manuscript and immutable archive versions unchanged.

Zelinsky gap-three (3,11) partial refinement: original bounds and envelopes from Mittal and Newton arXiv:2612.40701v1 §§2–3; independently authored incremental Lean code and exact qualification. Earlier result and version archive unchanged; no complete conjecture or priority claim.

P111 component-certified two-torsion matching proximity: prior Yu Gu, Simin You and Ruijia Zhang, arXiv:2612.39145v1 Problem 1 and Theorem 1.1 (fixed-forbidden-set algorithm and linear alternating-cycle bound). Independently authored scoped Lean sources only, no upstream copied source, no priority or broader complexity claim.

P058 exact complete-multipartite prescribed spanning path-cover criterion and cutoffs: original Hao Li and Yaqi Han, arXiv:2612.40234v1, prior asymptotic and individually cross-part scope credited. Independently authored native proof source; one Mathlib Hall dependency used at exact upstream pin, cache and source not redistributed in this increment. No general conjecture or priority claim.

P042 exact fixed native SL(2,F3) symmetric diameter: original Jezernik and Miščič arXiv:2612.39918v1; prior GraphSym Cayley census and arXiv:2512.05406v1 four-valent census credited. Independently authored scoped proof, no claim of priority or general Babai result. P074 structural K6 seed: prior Hongli Liao arXiv:2612.40510v1 Section 4.2 Theorem 4.1, first half; independent native formalization only, not 3-flow or full Tutte conjecture.

P088 finite tree-host far-apart minor-model packing: original Raj Kaul arXiv:2612.41025v1 and rooted-subtree greedy prior arXiv:2611.24477v1 Lemma 2.1 credited. Independently authored restricted native proof; used thirteen missing official Mathlib dependency modules from exact pinned repository; no upstream source or compiled cache redistributed, no priority or general planar claim.

- P037 source-only research: Naurazbekova and Umirbaev, arXiv:2612.39823v1, eq. 3.11 and 6.1, Lemma 6.1 and Theorem 6.2 ([source](https://arxiv.org/abs/2612.39823v1)). For any field K, on the specific original F15 projective orbit with nonzero r,s,k,l, starting from the scaled initial state, termination is equivalent to existence of d with s^(2^d)=1. This proves the exact projected orbit criterion in the specified family, with perpetual F7 and finite F3/F5/F17 controls. Not a general Engel, nil, Albert or full original conjecture statement; no generic first-zero timing theorem. No blanket redistribution license is asserted for upstream material.

- P060 source-only research: Chen, Folz and Shan, arXiv:2612.40224v1, Lemmas 2.4 and 2.5 ([source](https://arxiv.org/abs/2612.40224v1)). Actual low-row union/intersection compression preserves degree and incident cardinal information for the original cut incidence. For the specified terminal family, the sharp incidence cover cost is the sum of min(i,s) over i=1 through r; diagonal matching gives the sharp lower bound. An arbitrary subgraph of the compressed domain of maximum degree two has at most 2r incident edges. Chen, Folz and Shan Lemmas 2.4 and 2.5 already give compression and reversal in their proof; this formalizes the stated incidence bounds and sharp cover cost, not reversal of a linear-forest partition, sharp forest edge count or the full linear arboricity conjecture. No blanket redistribution license is asserted for upstream material.

- P074 continuing exact source scopes: Hongli Liao arXiv:2612.40510v1 Section4.2, Theorem4.1, and Section2.1 Lemma2.1 (classical Tutte equivalence); Jiaao Li and Hongli Liao arXiv:2612.40533v1 Section4.1 G9 p.22 and Lemmas2.1/2.2 p.5. The 12-vertex H before subdivision and ordinary no-flow obstruction are prior results, not a first-discovery claim. Native independent verification, exact local obstruction-size bound and improved sufficient order55 are limited to the specified forbidden-pair/min-degree class. No blanket license change.

- P022 source-only: [Pseudo-minimax and pseudo-finitely generated abelian groups](https://arxiv.org/abs/2612.41135v1) / [Interpreting a field in its Heisenberg group](https://arxiv.org/abs/2006.11805v2). The native upper-unitriangular Heisenberg group H(Q) is not elementarily equivalent in the actual first-order group language to any ultraproduct of finite arbitrary groups. The separating sentence uses a definable injective but non-surjective square map on the restricted rational squares; finite subtype pigeonhole and native Los theorem establish the contradiction. Finite H(F3) and square witness controls are actual. This is a limited first block of Fazyl and Markhabatov Question6.1, not a full H(K), pseudo-minimax or finitely generated center characterization. Malcev 1960 interpretation and Alvir et al. Lemma2.3 are prior; no priority claimed for standard techniques. No blanket license change.

- P105 source-only: [Nets in vector metric spaces: the iterated limit axiom, order continuity and net completions](https://arxiv.org/abs/2612.38015v1) / [The Archimedean order unitization of seminormed ordered vector spaces](https://arxiv.org/abs/2204.13688v2) / [Increasing sequences in ordered Banach spaces -- new theorems and open problems](https://arxiv.org/abs/2409.19768v1). For a complete normed additive commutative lattice group with solid norm and ordered addition, the explicit relation and gauge give the order-unit interval gauge, and correspond to standard Archimedean unitization of real Banach lattices with their standard real scalar structure. KB iff convergence of increasing upper-order-bounded sequences. KB implies convergence of arbitrary nonempty directed increasing upper-bounded nets and gauge convergence to zero for decreasing infimum-zero nets. Actual positive cone distance, interval gauge and real scalar controls. Prior van Dobben de Bruyn construction and Gluck regularity/Levi sequence-net equivalence credited. No order continuity implies KB claim, full JB classification, unitization universal-property construction, or complete Cevik Problem7.3 solution. No blanket license change.

- P113 indexed-deck and original constant-free term scopes: Dmitriy Zhuk, [Universal algorithms for the Constraint Satisfaction Problem](https://arxiv.org/abs/2612.39321v2), Section2.2 and Appendix A.3/A.8–A.11. Prior eventual symmetry obstruction and established combinatorial techniques credited; effective finite-order and specified arity/modulus scope only, no generic CSP solver or full original conjecture. No blanket license change.

- P032 finite exact radical-matrix and signed-word scopes: Dorian Kalir, Kory Pollicove, Ryan Watson, [Systems of higher homotopies and Koszul homomorphisms](https://arxiv.org/abs/2612.39843v1), Definition5.1.3 and Q5.3.9; prior characteristic-two example credited. No full strict Koszul claim.
- P045 [Shanshan Wang, The honeycomb inequality for regular polygonal norms](https://arxiv.org/abs/2612.40015v1), Theorem8.1, original radical factor and prior strict improvement; [Ismailescu and Kim](https://doi.org/10.1007/s00454-013-9562-5) area bound, classical Petty equality-case limitation. Abstract finite scalar sharpness only, not geometric sharpness. No blanket license change.

- [Physics Commons (OpenRSI-Physics), PC-653](https://openrsi.foundation/openrsi-physics/commons/p/PC-000653/): independent finite one-step Potts/Hamming Lean work, source/problem reference only; [Physics Commons license](https://github.com/OpenRSI-Foundation/physics-commons/blob/main/LICENSE) applies to its own material, no copied problem prose or checker. Prior Dobrushin/path coupling and [Gheissari–Lubetzky](https://arxiv.org/abs/1607.02182v3) credited. No blanket license change.
- [IAR Schur S6](https://iar.center/p/Math.Schur.S6/agent.txt): the fixed 545 digit seed in [IARSchurEditSeed.lean](lean/iar-schur6-545-edit47/IARSchurEditSeed.lean) reproduces [Onur Eser’s published witness](https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/2c31a220eb37ba71a8dc1e6a85135c487e6c778a/certificates/schur/schur-6-lower-545.txt) at Leaps in Bounds commit 2c31a220eb37ba71a8dc1e6a85135c487e6c778a. Copyright (c) 2025 Daniel Munro, MIT; [exact upstream license](lean/iar-schur6-545-edit47/LICENSE-Leaps-MIT.txt), [original metadata and credit](https://raw.githubusercontent.com/daniel-munro/leaps-in-bounds/2c31a220eb37ba71a8dc1e6a85135c487e6c778a/certificates/schur/schur-6-lower-545.yml). This attribution covers reused seed material, not a blanket license for other work. No new Schur record or full problem claim.

- [Petersen is not recognizable by ordinary adjacency spectrum](https://iar.center/p/Math.OpenConj.BarrancaRS.Petersen/agent.txt): Barranca DOI 10.23860/diss-1678; Godsil–McKay DOI 10.1007/BF02189621; Van Dam–Haemers–Spence DOI 10.1016/S0195-6698(03)00100-8. Independently constructed explicit switched pair; prior census credited. Complete concrete IAR Petersen case; no general Barranca characterization, minimum, priority or IAR submission. No copied problem prose or external submission.

- [Fixed Rosin QDM seventh-column obstruction](https://iar.center/p/Math.MOLS.N22): Rosin arXiv:2611.16299v1 §8.1; exact numerical seed under MIT license (see group LICENSE-Rosin-MIT.txt). No arbitrary QDM, MOLS upper bound or IAR improvement/score. No copied problem prose or external submission. [Exact upstream license](lean/iar-mols22-fixed-qdm/LICENSE-Rosin-MIT.txt).

- [Fixed binary code whole-coset replacement obstruction](https://iar.center/p/Math.Code.A22_10/agent.txt): Östergård DOI 10.1007/s10623-004-1723-3, parity-extended known code; exact numerical seed MIT Leaps in Bounds, copyright 2025 Daniel Munro. No arbitrary deletion, two-coset, global A(22,10), new record or IAR score. No copied problem prose or external submission. [Exact upstream license](lean/iar-binary22-fixed-coset/LICENSE-Leaps-MIT.txt).

- [Finite periodic color rows and labelled cyclic tables](https://openrsi.foundation/openrsi-physics/commons/p/PC-003531/): Feldheim–Peled arXiv:1309.2340 §2 Proposition 2.2, prior lifting/winding framework. Given hypotheses and guards only; no full torus lift, trace formula, double saturation or infinite Gibbs classification. No copied problem prose or external submission.

- [Finite adaptive linear range parity](https://arxiv.org/abs/2612.38361v1): Young Kun Ko Q1.4; original mathematical subproblem cited, independently authored implementation and fixed-grid semantics only. Not general dynamic cell-probe complexity, nonlinear memory, full range-parity problem or randomized lower bound. No copied problem prose or external submission.

- [Geodetic graph clique separator implications](https://problems.talksofrecord.com/problem/characterization-of-geodetic-graphs/): ISAAC 2020 Lemma 8 and prior geodetic census credited; no copied paper prose. Classical related separator implication, not general Ore characterization, named 2-connectivity equivalence or priority claim. No copied problem prose or external submission.

- [Arbitrary-colour monochromatic reachability versus rainbow cycles](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles): GR04 DOI 10.1016/j.disc.2003.11.015; predicate/seed lineage from the Formal Conjectures Authors (Sánchez Castro 2017 citation), modified colour normalization and one arc; standard sink extension; see Apache-2.0 attribution. Refutes the second arbitrary-colour question, not the three-colour Sands–Sauer–Woodrow conjecture; no priority, minimality or upstream acceptance. [LICENSE-FC-Apache-2.0.txt](lean/fc-devos-rainbow-cycle-counterexample/LICENSE-FC-Apache-2.0.txt). [THIRD-PARTY-NOTICE.md](lean/fc-devos-rainbow-cycle-counterexample/THIRD-PARTY-NOTICE.md).

- [Conditional integer certificates and width-two compression for tree-drawing questions](https://problems.talksofrecord.com/problem/complexity-of-minimum-width-ideal-tree-drawings/): Biedl, JGAA 21(4), 2017, DOI 10.7155/jgaa.00432. Bound proof adapts Anne Baanen Matrix.det_le; explicit Apache-2.0 attribution/license included. Conditional algebraic and width-two geometry statements only; not arbitrary segment intersection, full tree drawing, general width, NP membership or hardness. [LICENSE-Mathlib-Apache-2.0.txt](lean/opl168-ideal-width-integer-certificates/LICENSE-Mathlib-Apache-2.0.txt). [THIRD-PARTY-NOTICE.md](lean/opl168-ideal-width-integer-certificates/THIRD-PARTY-NOTICE.md).

- [Sharp complex product–mean inequality and equality cases](https://openproblemgarden.org/op/inequality_of_complex_numbers): OPG feanor 2010; Petrov existence bound (2011), Blatter local half observation (2010). Independently authored finite block and strictness proofs. Original existence already solved; prior local quadratic observation credited. No first-discovery claim or unproved cosine characterization.

- [Exact reset threshold in a 13-state circular one-point idempotent subfamily](https://iar.center/p/Community.Formal.ErnConjectureFor13): Dubuc 1998 circular automata and 1996 biased circular automata; Kisielewicz–Kowalski–Szykuła arXiv:1607.04025. Existing circular-family bounds credited. Specific family only; general binary 13-state conjecture remains open and no IAR submission or priority.

- [Matrix-free conditional one-edge extension obstruction](https://iar.center/p/Math.Ramsey.3_3_3_3/agent.txt): Chung 1973 DOI 10.1016/0012-365X(73)90125-8; Shetler–Wurtz–Radziszowski 2012 DOI 10.1137/110846622. Generic own proof; includes three earlier audited Degree helpers. Conditional only; no existence of reference, fixed seed data, global Ramsey bound or IAR score.

- [Exact finite suffix–prefix avoiding profile at word length two](https://mathoverflow.net/questions/508648/maximal-sets-of-strings-with-no-prefix-suffix-overlap): Zakharov arXiv:2602.20143v2; Rybin. Literal predicates specialized from the Formal Conjectures Authors, Apache-2.0. Exact finite length-two profile only; general original solved by Zakharov, no first-discovery or general-length claim. [LICENSE-FC-Apache-2.0.txt](lean/fc-suffix-prefix-length2-exact/LICENSE-FC-Apache-2.0.txt). [THIRD-PARTY-NOTICE.md](lean/fc-suffix-prefix-length2-exact/THIRD-PARTY-NOTICE.md).

- [Finite supported repetition and kite itinerary bounds](https://openrsi.foundation/openrsi-physics/commons/p/PC-000691/): Schwartz 2026 Luminy notes Conjecture 4.3 and prior kite work; Tabachnikov Geometry and Billiards section 4.4. Not infinite unboundedness or the almost-everywhere conjecture; known irrational kite results credited.

- [Finite periodic color rows and labelled cyclic tables](https://openrsi.foundation/openrsi-physics/commons/p/PC-003531/): Feldheim–Peled arXiv:1309.2340 section 2, prior lifting and winding framework. Given hypotheses and guards, not unrestricted finite torus or infinite Gibbs classification.

- [Local tournament arc reversal and cyclic triangles](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/AdamConjecture.lean): Native predicates specialized from the Formal Conjectures Authors; Thomassen 2023, DOI 10.1016/j.jctb.2023.01.005; original tournament variant BR79/BG09. Scope remains conditional. Local transfer only, no existence of such an arc or full Adam tournament conjecture. Prior directed-graph counterexamples credited; no priority. [Upstream license](lean/fc-adam-tournament-local-reversal/LICENSE-FC-Apache-2.0.txt).

- [Complete multipartite connectivity, path removal and edge toughness](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/LovaszPathRemoval.lean): Two distinct original problems: Lovász path removal and MO210811 toughness. Prior native IsKConnected/Connectivity definitions from the Formal Conjectures Authors; Gollin–Milanič–Ogrin arXiv:2603.05100v1 Prop4.16/Thm1.2. The shared exact dependency modules are included once. Lovász threshold only complete multipartite graphs, not arbitrary graphs. MO210811/Kriesell general conjecture not solved; original t-toughness remains prerequisite. No priority or independent first-discovery claim. [Upstream license](lean/fc-multipartite-path-removal-toughness/LICENSE-FC-Apache-2.0.txt).

- [Erdős 396 prime-power carry and factorial-window demands](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/ErdosProblems/396.lean): Formal Conjectures immutable original semantics; Pomerance DOI 10.4169/amer.math.monthly.122.7.636; jdehorty/erdos396 earlier single-digit and ordinary barrier. Local necessary conditions only; original existential divisibility remains open. Pomerance and previous ordinary carry/barrier results credited. [Upstream license](lean/fc-erdos396-prime-power-factorial-window/LICENSE-FC-Apache-2.0.txt).

- [Exact finite arithmetic certificates for ideal-width tree drawing](https://problems.talksofrecord.com/problem/complexity-of-minimum-width-ideal-tree-drawings/): Biedl JGAA 21(4) 2017 DOI 10.7155/jgaa.00432; previous Anne Baanen adaptations and Mathlib Apache-2.0 notice preserved. Exact conditional finite proofs. No tree encoding/combinational validity or polynomial bit-complexity verification or NP classification. Fixed relations and positive width only; not full unrestricted drawing problem.

- [Finite directed-cycle attachment, level and middle-cut constraints](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/ChudnovskySeymourSullivan.lean): Formal Conjectures Authors exact original Digraph semantics; Liang–Xu arXiv:1204.4516 and Sullivan thesis prior. No copied official objects or unrelated source. Only actual conditional local/whole strongly connected order and middle-level cut statements; no general SCC decomposition, global feedback arc bound or full Sullivan conjecture. [Upstream license](lean/fc-sullivan-mixed-cycle-local/LICENSE-FC-Apache-2.0.txt).

- [A dangerous acyclic one-tail reference graph](https://problems.talksofrecord.com/problem/dangerous-reference-graphs-paradoxicality/): Zeng 2026 arXiv:2612.14981v1 prior dangerous graph construction and status; independently typed local graph statements, no priority. No formal finitary-minor/countability/twin result or full original resolution; prior Zeng credited.

- [Finite signed Kempe connectivity cardinal identity](https://openrsi.foundation/openrsi-physics/commons/p/PC-001540/): Classical WSK component switch and Moore–Newman four-coloring prior credited; no first-theorem claim. Actual finite count even when sample empty, not infinite-volume, torus, exponent, score or priority. Normalization only when sample nonempty.

- [Capped Sullivan feedback bound for finite digraphs](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/ChudnovskySeymourSullivan.lean): Formal Conjectures Authors Apache-2.0 predicate attribution remains. Liang–Xu arXiv:1204.4516, Kai Lum high-girth small-order result, and CFZ arXiv:2612.38920 (distinct second-neighbourhood scope) are prior context. Conditional capped subclass only, not unrestricted Sullivan or priority.

- [Complete sorted coordinate-spread spectrum for q-Fano local constraints](https://problems.talksofrecord.com/problem/existence-of-the-q-fano-plane/): Braun, arXiv:2612.20612v1, section 3 Lemma 3; all 35/56 data and native certificates independently generated, not copied. No general abstract-isomorphism transfer, histogram claim, q-Fano existence or alpha bound.

- [Revised ST conjecture with at most four attached vertices](https://arxiv.org/html/2612.21926v1#S3): Du–Zhan revised ST, arXiv:2612.21926v1 section 3 Conjecture 4; the old conjecture refutation is earlier in that paper. Cameron–Thomassen rotation/parity prior acknowledged; own native graph code and generated templates. Not unrestricted revised ST, not a general parity-driven attachment detour or a new refutation of the old conjecture.

- [Outward-permutive cellular automata: finite words and conditional cylinder-law oscillation](https://problems.talksofrecord.com/problem/almost-sure-density-classification-bernoulli-binary-1d-cellular-automata/): Taati arXiv:1502.06471v2, classical permutivity and Pivato–Yassawi; original own research sources only, ordinary Mathlib imports, no copied dependency sources. Conditional cylinder law; no verified canonical infinite-product identification or unrestricted density classification.

- [Conditional incidence and repetition profile for Cover(19,4,3)](https://iar.center/problems?category=math-combinatorics-extremal&status=all): Original IAR Math.Cover.C19_4_3 and LJCR 257 <= C <= 258; exact mathematical derivation, no copied covering data. Necessary conditional profile only; neither existence nor nonexistence of a 257-block cover, no optimality or triangle-decomposition claim.

- [Revised ST bounded four hubs and conditional native hub detour](https://arxiv.org/html/2612.21926v1#S3): Du–Zhan revised ST and Cameron–Thomassen parity method credited. All sources independently authored; prior bounded4 remains separate exact scope. Not a proof that the needed direct-cycle state and parity subgraph arise from an arbitrary original path; not unrestricted revised ST.

- [Conditional incidence, matchings and exact 42 low triangles for Cover(19,4,3)](https://iar.center/problems?category=math-combinatorics-extremal&status=all): Original IAR Math.Cover.C19_4_3 and LJCR bounds. Own arguments and no copied covering dataset. Necessary conditions only, not a 257-block construction, impossibility or optimum.

- [Native quotient-field and rank-minimum certificates for a q-matroid direct-sum subproblem](https://problems.talksofrecord.com/problem/representability-of-direct-sums-of-q-matroids/): Original OPL-000144 and prior Ceria–Jurrius direct-sum rank definition; own proofs with actual Lean4.38-rc2 and pinned Mathlib. Earlier bit-code pure Init proofs retained at same compiler pin. No matrix basis GY^T transport, degree9/global minimum claim or general q-matroid representability theorem.
- [fc-wow40-path-cover-forest](lean/fc-wow40-path-cover-forest/): The literal WOWII40 quantities in `FCWOW40Ambient.lean` adapt the pinned [Formal Conjectures GraphConjecture40](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/86db5cb427001427c05557c9bfb2d099974337a5/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean), [PathCover](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/86db5cb427001427c05557c9bfb2d099974337a5/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/PathCover.lean) and [Induced](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/86db5cb427001427c05557c9bfb2d099974337a5/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Induced.lean) definitions. Copyright 2025 (GraphConjecture40) and 2026 (PathCover and Induced), The Formal Conjectures Authors, and applicable Apache-2.0 terms are retained, including the repository's exact upstream license copy. The literal acyclicity predicate in `FCWOW40BridgeFiber.lean` credits Kyle Miller and pinned Mathlib; applicable upstream bipartite/coloring contributors are retained in source. Independently authored proof bodies credit prior [Ying Chen special cases](https://raw.githubusercontent.com/yingchen066/lhd-extremal-graphs-lean/c5d87a43eda6/LHDExtremalGraphs/WOW40.lean), not copied. No unrestricted or priority claim.
- [opl181-longest-path-intersection](lean/opl181-longest-path-intersection/): Credits [Ivan Agarsky](https://arxiv.org/abs/2612.39454v1) for the published graph topology, six designated routes, prior k=6 result and earlier 192-vertex example. The reweighting, exact native graph and proof development are independently authored; [Henry Chan Jung's related arm-shortening work](https://doi.org/10.5281/zenodo.25628243) is credited. Papers and third-party proof repositories are linked, not redistributed. No claim of minimal graph order, exact total number of longest paths or priority. Agarsky's prior uniform edge-subdivision family (Theorem 4) and his Appendix B inequalities for equal arm lengthening are also credited.
- [opl179-gallai-local-transversal](lean/opl179-gallai-local-transversal/): Independently authored Lean proofs using pinned Mathlib APIs. Original OPL-000179, [Cerioli–Lima](https://doi.org/10.1016/j.dam.2019.03.022), [Lima–Nikabadi](https://arxiv.org/abs/2409.07366) and [de Lima–Nikabadi–Rzążewski](https://arxiv.org/abs/2510.17312v2) are credited as prior work; no third-party source, paper text or dataset is reproduced. No priority claim.
- [opl295-high-inversion-strip-count](lean/opl295-high-inversion-strip-count/): Independently authored Lean proofs using native APIs from the pinned Lean and Mathlib toolchains. Original OPL-000295, [Linusson–Verkama](https://arxiv.org/abs/2408.15075v2) and [Meng](https://arxiv.org/abs/2609.06717v2) are credited for the original problem and prior low-inversion and residual-region results; no third-party code, manuscript text or data is reproduced. No priority claim.
- [p032-taylor-obstruction](lean/p032-taylor-obstruction/): Independently written, AI-assisted Lean sources and mathematical argument. [Kalir, Pollicove and Watson](https://arxiv.org/abs/2612.39843v1) posed Question 5.3.9. [Briggs, Cameron, Letz and Pollitz](https://doi.org/10.1017/fms.2025.21) give the dominant monomial case, the Taylor algebra description and the presentation conditions. No third-party source or paper text is reproduced. No priority or endorsement claim. The current source-facing terminal gives the explicit rational counterexample; the previously registered low-degree results remain unchanged.
- [p022-heisenberg-finite-generation](lean/p022-heisenberg-finite-generation/): Independently authored, AI-assisted Lean proof development using the pinned Lean and Mathlib APIs. Credits [Zh. G. Fazyl and N. D. Markhabatov](https://arxiv.org/abs/2612.41135v1), Question 6.1, for the original problem, and [Alvir et al.](https://arxiv.org/abs/2006.11805v2), Lemma 2.3, and Malcev's 1960 interpretation for the prior Heisenberg-group interpretation. The earlier finite-factor formalization is preserved in its original group; the four migrated modules in this new toolchain are compatibility evidence, not new mathematics. No priority claim.
- [fc-ssw-strict-small-cycles](lean/fc-ssw-strict-small-cycles/): Independent AI-assisted Lean proof development and checked finite certificates for the three-colour [Sands–Sauer–Woodrow first question](https://www.openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles). The Formal Conjectures Authors’ Apache-2.0 predicates, tournament convention and original problem statement are credited with the included license and notice. Galeana-Sánchez and O’Reilly-Regueiro’s [2012 asymmetric-closure reasoning](https://www.matem.unam.mx/~eugenia/papers/NucTrayMono.pdf), including the three-cycle exclusion in the proof of Theorem 2, is prior; no first-discovery or complete-conjecture claim. This is separate from the repository’s DeVos second-question counterexample. Earlier ABI migrations are not new mathematics.
- [q810-separation-query](lean/q810-separation-query/): Independent AI-assisted mathematical proof construction and Lean formalization using pinned Lean and Mathlib. Credits [Harviainen, Parviainen and Sharma](https://arxiv.org/html/2603.09563v1), Section 2 and Section 3.2 Conjecture 1, including the prior chain theorem (Theorem 2), and [Corneil, Lerchs and Stewart Burlingham (1981)](https://doi.org/10.1016/0166-218X(81)90013-5) for the classical complement-reducible graph decomposition. The proof assumes the displayed recursive certificate rather than establishing its equivalence with general cographs or P4-free graphs. Source text from the paper is not reproduced. No first-discovery, priority or endorsement claim. The [5 October 2026 research packet](https://github.com/10m-u/open-problems-catalog/blob/8967f4f70776856b3dfc0b2494ed73167b15ee0c/solutions/packet-2026-10-05/bks_research_results.md) reports prior endpoint-certificate and complete-multipartite overlap and checks through order seven; those checks have not been independently reproduced here.
