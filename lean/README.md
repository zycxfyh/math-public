# Lean proofs

<!-- Generated with python -B -m atlas guides. Edit atlas/families.toml or atlas/guides.py. -->

[Collection](../README.md) · [Reading guide](../preprints/README.md) · [Declaration records](formalization.yaml) · [Replay instructions](../ci/README.md)

The projects have different Lean and Mathlib revisions. Use the recorded compiler and dependency pins for the group you are reading. Some groups reuse module names. Identify a result by **group and fully qualified declaration name**.

## Locate a declaration

From a full clone, with Python 3.11 or later and PyYAML installed, run the following at the repository root.

```sh
python -B -m atlas find CubeCover4.original_needs_four_iff
python -B -m atlas find ConnectedEdgePartitions.edge_count_mod_compatible --json
```

The second query returns separate locations in different projects. The [interactive catalogue](../atlas/README.md) can also filter by axiom set size and proof group.

## Replay groups

Open a project below or pass its exact directory name to the [Lean proof replay workflow](../.github/workflows/lean.yml). The planning step checks sources and metadata. A replay additionally checks elaborated declarations, axiom sets and their dependencies. For historical verification evidence, read the linked research notes.

| Group relative to `lean/` | Lean | Research notes |
| --- | --- | --- |
| [`p022-heisenberg-finite-generation`](p022-heisenberg-finite-generation/) | 4.38.0-rc2 | [Heisenberg rational group finite, finitely generated, Chernikov and minimax-center ultraproduct obstructions](../lean/p022-heisenberg-finite-ultraproduct/README.md) |
| [`p022-heisenberg-finite-ultraproduct`](p022-heisenberg-finite-ultraproduct/) | 4.35.0 | [Heisenberg rational group finite, finitely generated, Chernikov and minimax-center ultraproduct obstructions](../lean/p022-heisenberg-finite-ultraproduct/README.md) |
| [`erdos934-abelian`](erdos934-abelian/) | 4.35.0 | [Abelian Cayley extrema for Erdős #934](../preprints/erdos934-abelian/README.md) |
| [`lovasz-deletion-matchings`](lovasz-deletion-matchings/) | 4.35.0 | [Vertex-deletion perfect matchings](../preprints/lovasz-deletion-matchings/README.md) |
| [`wang-wu-ore-trees`](wang-wu-ore-trees/) | 4.37.0-rc1 | [Prescribed odd-degree spanning trees](../preprints/wang-wu-ore-trees/README.md) |
| [`p076-connected-isolation`](p076-connected-isolation/) | 4.38.0-rc2 | [Higher-connectivity clique isolation](../preprints/p076-connected-isolation/README.md) |
| [`p073-ulam-n5`](p073-ulam-n5/) | 4.38.0-rc2 | [Five- and six-symbol Ulam anticodes](../preprints/p073-ulam-n5/README.md) |
| [`p062-wild-matching-stability`](p062-wild-matching-stability/) | 4.35.0 | [Wild-matching Ramsey stability](../preprints/p062-wild-matching-stability/README.md) |
| [`p059-abelian-cayley`](p059-abelian-cayley/) | 4.38.0-rc2 | [Strict oriented diameter of Abelian Cayley graphs](../preprints/p059-abelian-cayley/README.md) |
| [`p070-connected-six`](p070-connected-six/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold1204`](p070-connected-six/threshold1204/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold2008`](p070-connected-six/threshold2008/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold537`](p070-connected-six/threshold537/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold579`](p070-connected-six/threshold579/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold648-mod3`](p070-connected-six/threshold648-mod3/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold658`](p070-connected-six/threshold658/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold802`](p070-connected-six/threshold802/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-connected-six/threshold936`](p070-connected-six/threshold936/) | 4.35.0 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p070-inflation-iff-438`](p070-inflation-iff-438/) | 4.38.0-rc2 | [Connected six-edge partitions of inflated bipartite cubic skeletons](../preprints/p070-connected-six/README.md) |
| [`p065-bipartite-profile`](p065-bipartite-profile/) | 4.35.0 | [Balanced partitions of bipartite graphs for finite real powers](../preprints/p065-bipartite-profile/README.md) |
| [`p111-forbidden-sum-matching`](p111-forbidden-sum-matching/) | 4.35.0 | [Two-torsion forbidden-sum matching proximity](../lean/p111-forbidden-sum-matching/README.md) |
| [`p058-multipartite-paired-paths`](p058-multipartite-paired-paths/) | 4.35.0 | [Prescribed spanning path covers](../lean/p058-multipartite-paired-paths/README.md) |
| [`p074-claw-seed-bound`](p074-claw-seed-bound/) | 4.35.0 | [Claw-free forbidden-pair connectivity and flow](../lean/p074-claw-seed-bound/README.md) |
| [`p088-tree-host-minor-packing`](p088-tree-host-minor-packing/) | 4.35.0 | [Finite tree-host far-apart minor packing](../lean/p088-tree-host-minor-packing/README.md) |
| [`p060-cut-compression-incidence-cover`](p060-cut-compression-incidence-cover/) | 4.38.0-rc2 | [Cut compression and sharp terminal incidence cover cost](../lean/p060-cut-compression-incidence-cover/README.md) |
| [`iar-schur6-545-edit47`](iar-schur6-545-edit47/) | 4.38.0-rc2 | [Fixed published Eser 545 Schur edit obstruction](../lean/iar-schur6-545-edit47/README.md) |
| [`iar-petersen-rs`](iar-petersen-rs/) | 4.38.0-rc2 | [Petersen is not recognizable by ordinary adjacency spectrum](../lean/iar-petersen-rs/README.md) |
| [`iar-mols22-fixed-qdm`](iar-mols22-fixed-qdm/) | 4.38.0-rc2 | [Fixed Rosin QDM seventh-column obstruction](../lean/iar-mols22-fixed-qdm/README.md) |
| [`opl362-geodetic-clique-separator`](opl362-geodetic-clique-separator/) | 4.38.0-rc2 | [Geodetic graph clique separator implications](../lean/opl362-geodetic-clique-separator/README.md) |
| [`fc-devos-rainbow-cycle-counterexample`](fc-devos-rainbow-cycle-counterexample/) | 4.35.0 | [Arbitrary-colour monochromatic reachability versus rainbow cycles](../lean/fc-devos-rainbow-cycle-counterexample/README.md) |
| [`fc-ssw-strict-small-cycles`](fc-ssw-strict-small-cycles/) | 4.38.0-rc2 | [Sands–Sauer–Woodrow small strict cycles and seven-vertex words](../lean/fc-ssw-strict-small-cycles/README.md) |
| [`q810-separation-query`](q810-separation-query/) | 4.38.0-rc2 | [One-edge nearest neighbor in recursive separation-query graphs](../lean/q810-separation-query/README.md) |
| [`opl168-ideal-width-integer-certificates`](opl168-ideal-width-integer-certificates/) | 4.35.0 | [Exact finite arithmetic certificates for ideal-width tree drawing](../lean/opl168-ideal-width-integer-certificates/README.md) |
| [`iar-chung-matrix-free-conditional-template`](iar-chung-matrix-free-conditional-template/) | 4.35.0 | [Matrix-free conditional one-edge extension obstruction](../lean/iar-chung-matrix-free-conditional-template/README.md) |
| [`fc-adam-tournament-local-reversal`](fc-adam-tournament-local-reversal/) | 4.35.0 | [Local tournament arc reversal and directed simple cycles](../lean/fc-adam-tournament-local-reversal/README.md) |
| [`fc-multipartite-path-removal-toughness`](fc-multipartite-path-removal-toughness/) | 4.35.0 | [Complete multipartite connectivity, path removal and edge toughness](../lean/fc-multipartite-path-removal-toughness/README.md) |
| [`fc-sullivan-mixed-cycle-local`](fc-sullivan-mixed-cycle-local/) | 4.35.0 | [Capped Sullivan feedback bound for finite digraphs](../lean/fc-sullivan-mixed-cycle-local/README.md) |
| [`opl154-one-tail-dangerous-graph`](opl154-one-tail-dangerous-graph/) | 4.35.0 | [A dangerous acyclic one-tail reference graph](../lean/opl154-one-tail-dangerous-graph/README.md) |
| [`opl163-qfano-spread-partial`](opl163-qfano-spread-partial/) | 4.35.0 | [Complete sorted coordinate-spread spectrum for q-Fano local constraints](../lean/opl163-qfano-spread-partial/README.md) |
| [`fc-st-four-hub-local`](fc-st-four-hub-local/) | 4.35.0 | [Revised ST bounded four hubs and conditional native hub detour](../lean/fc-st-four-hub-local/README.md) |
| [`iar-cover-19-4-3-critical-profile`](iar-cover-19-4-3-critical-profile/) | 4.35.0 | [Conditional incidence, matchings and exact 42 low triangles for Cover(19,4,3)](../lean/iar-cover-19-4-3-critical-profile/README.md) |
| [`opl144-native-finite-bit-code-certificates`](opl144-native-finite-bit-code-certificates/) | 4.38.0-rc2 | [Native quotient-field, rank-minimum and matrix certificates for a q-matroid direct-sum subproblem](../lean/opl144-native-finite-bit-code-certificates/README.md) |
| [`opl181-longest-path-intersection`](opl181-longest-path-intersection/) | 4.35.0 | [Six longest paths with empty intersection in a parametric graph family](../lean/opl181-longest-path-intersection/README.md) |
| [`fc-wow40-path-cover-forest`](fc-wow40-path-cover-forest/) | 4.35.0 | [WOWII40 path-cover and induced-forest bounds in restricted graph classes](../lean/fc-wow40-path-cover-forest/README.md) |
| [`opl179-gallai-local-transversal`](opl179-gallai-local-transversal/) | 4.35.0 | [Local Gallai conditions and longest-path transversals](../lean/opl179-gallai-local-transversal/README.md) |
| [`opl295-high-inversion-strip-count`](opl295-high-inversion-strip-count/) | 4.35.0 | [Fixed-inversion monotonicity in a guarded high-inversion strip](../lean/opl295-high-inversion-strip-count/README.md) |
| [`nci-height3`](nci-height3/) | 4.38.0-rc2 | [Non-cancelling intersections height boundary](../preprints/nci-height-boundary/README.md) |
| [`nci-height4`](nci-height4/) | 4.35.0 | [Non-cancelling intersections height boundary](../preprints/nci-height-boundary/README.md) |
| [`zelinsky-nine-prime`](zelinsky-nine-prime/) | 4.35.0 | [Zelinsky’s nine-prime cases](../preprints/zelinsky-nine-prime/README.md) |
| [`erdos962-finite`](erdos962-finite/) | 4.35.0 | [Erdős #962 and the 209 plateau](../preprints/erdos962-finite/README.md) |
| [`erdos938-finite`](erdos938-finite/) | 4.35.0 | [Erdős #938 powerful numbers](../preprints/erdos938-finite/README.md) |
| [`fc-erdos396-prime-power-factorial-window`](fc-erdos396-prime-power-factorial-window/) | 4.35.0 | [Erdős 396 prime-power carry and factorial-window demands](../lean/fc-erdos396-prime-power-factorial-window/README.md) |
| [`p031-faithful-trace`](p031-faithful-trace/) | 4.38.0-rc2 | [Weaver Q5.1 and one-dimensional Q5.2](../preprints/p031-faithful-trace/README.md) |
| [`p028-imm-localization`](p028-imm-localization/) | 4.35.0 | [IMM localization, Problem 9.2](../preprints/p028-imm-localization/README.md) |
| [`p029-imm-split3`](p029-imm-split3/) | 4.35.0 | [Faithful IMM modules over a split ring](../preprints/p029-imm-split3/README.md) |
| [`p032-taylor-obstruction`](p032-taylor-obstruction/) | 4.38.0-rc2 | [A rational Taylor counterexample to strict Koszul presentations](../preprints/p032-taylor-obstruction/README.md) |
| [`p033-positive-quadratic`](p033-positive-quadratic/) | 4.38.0-rc2 | [Nonnegative quadratic plenary maps](../preprints/p033-positive-quadratic/README.md) |
| [`p036-rank5-squarezero`](p036-rank5-squarezero/) | 4.38.0-rc2 | [Monogenic rank-five square-zero ideal subclass](../preprints/p036-rank5-squarezero/README.md) |
| [`p036-rank5-squarezero/q0-native-435`](p036-rank5-squarezero/q0-native-435/) | 4.35.0 | [Monogenic rank-five square-zero ideal subclass](../preprints/p036-rank5-squarezero/README.md) |
| [`p037-projective-orbit-termination`](p037-projective-orbit-termination/) | 4.38.0-rc2 | [Projective orbit termination in the F15 algebra](../lean/p037-projective-orbit-termination/README.md) |
| [`p042-sl23-diameter`](p042-sl23-diameter/) | 4.35.0 | [Exact symmetric generating diameter of SL(2,F3)](../lean/p042-sl23-diameter/README.md) |
| [`opg-complex-product-sharp-half`](opg-complex-product-sharp-half/) | 4.35.0 | [Sharp complex product–mean inequality and equality cases](../preprints/opg-complex-product-sharp-half/README.md) |
| [`pc691-finite-outer-billiard-repeat`](pc691-finite-outer-billiard-repeat/) | 4.38.0-rc2 | [Finite supported repetition and kite itinerary bounds](../lean/pc691-finite-outer-billiard-repeat/README.md) |
| [`opl180-outward-permutive-temporal-words`](opl180-outward-permutive-temporal-words/) | 4.35.0 | [Outward-permutive cellular automata: finite words and conditional cylinder-law oscillation](../lean/opl180-outward-permutive-temporal-words/README.md) |
| [`p105-aou-regularity`](p105-aou-regularity/) | 4.35.0 | [Standard Archimedean order unitization and KB regularity](../lean/p105-aou-regularity/README.md) |
| [`first-nonzero-half-code`](first-nonzero-half-code/) | 4.35.0 | [First-nonzero half coding of integer row pairs](../preprints/first-nonzero-half-code/README.md) |
| [`p064-exact-cover4`](p064-exact-cover4/) | 4.38.0-rc2 | [Exact covers of the real four-cube](../preprints/p064-exact-cover4/README.md) |
| [`p045-conditional-honeycomb-factors`](p045-conditional-honeycomb-factors/) | 4.35.0 | [Conditional discrete honeycomb factors](../lean/p045-conditional-honeycomb-factors/README.md) |
| [`pc653-critical-potts-hamming`](pc653-critical-potts-hamming/) | 4.38.0-rc2 | [Critical Potts one-step Hamming obstruction](../lean/pc653-critical-potts-hamming/README.md) |
| [`p020-matchcount`](p020-matchcount/) | 4.38.0-rc2 | [Matching-count comparison depths](../preprints/p020-matchcount/README.md) |
| [`p113-indexed-subword-spectra`](p113-indexed-subword-spectra/) | 4.35.0 | [Indexed subword spectra and original term symmetry](../lean/p113-indexed-subword-spectra/README.md) |
| [`p112-adaptive-linear-range-parity`](p112-adaptive-linear-range-parity/) | 4.38.0-rc2 | [Finite adaptive linear range parity](../lean/p112-adaptive-linear-range-parity/README.md) |
| [`iar-cerny13-simple-idempotent`](iar-cerny13-simple-idempotent/) | 4.35.0 | [Exact reset threshold in a 13-state circular one-point idempotent subfamily](../lean/iar-cerny13-simple-idempotent/README.md) |
| [`fc-suffix-prefix-length2-exact`](fc-suffix-prefix-length2-exact/) | 4.35.0 | [Exact finite suffix–prefix avoiding profile at word length two](../lean/fc-suffix-prefix-length2-exact/README.md) |
| [`pc3531-near-saturated-periodic-rows`](pc3531-near-saturated-periodic-rows/) | 4.38.0-rc2 | [Finite periodic color rows and labelled cyclic tables](../lean/pc3531-near-saturated-periodic-rows/README.md) |
| [`pc1540-finite-signed-kempe-cardinality`](pc1540-finite-signed-kempe-cardinality/) | 4.35.0 | [Finite signed Kempe connectivity cardinal identity](../lean/pc1540-finite-signed-kempe-cardinality/README.md) |
| [`hughes-normal65-onset`](hughes-normal65-onset/) | 4.35.0 | [Normal (6,5) finite-deck onset](../preprints/hughes-normal65-onset/README.md) |
| [`p077-pfree-without-integers`](p077-pfree-without-integers/) | 4.38.0-rc2 | [Literal P-free comparison without integers](../preprints/p077-pfree-without-integers/README.md) |
| [`iar-binary22-fixed-coset`](iar-binary22-fixed-coset/) | 4.38.0-rc2 | [Fixed binary code whole-coset replacement obstruction](../lean/iar-binary22-fixed-coset/README.md) |

## Source-only projects

### [Heisenberg rational group finite, finitely generated, Chernikov and minimax-center ultraproduct obstructions](../lean/p022-heisenberg-finite-ultraproduct/README.md)

Specific progress on Q6.1: H(Q) is not elementarily equivalent to ultraproducts of finite groups, finitely generated groups, arbitrary mixtures of finitely generated and periodic-radicable-finite-quotient factors (including Chernikov groups), or factors with an explicit minimax-center presentation. Every Chernikov group and soluble minimax group supplies the respective native structural data by the cited external structure results (for minimax, subgroup inheritance and original §2.4); no Lean equivalence with a general named class is asserted. The finite scalar-operation, class-two and witness sentences transfer by Łoś in the minimax proof. These results exclude the polycyclic, Chernikov and soluble minimax branches for H(Q), not all H(K), arbitrary mixtures of all three presentations, a classification of all soluble groups, a full Q6.1 solution or priority. The earlier sources and evidence are unchanged. Prior structural definitions, Malcev and Alvir et al. are credited.

[`P022.not_ultraproduct_minimax_center`](../lean/p022-heisenberg-finite-generation/P022MinimaxSentence.lean#L127)

### [Two-torsion forbidden-sum matching proximity](../lean/p111-forbidden-sum-matching/README.md)

With closed matching cells, a rollback condition and label gains killed by 2, the number of selected cells satisfies 2^|S| ≤ |F| + 1. The hypotheses include the cell decomposition. A counterexample modulo four shows why the condition on gains matters.

[`P111BinaryFlip.strict_cell_proximity`](../lean/p111-forbidden-sum-matching/P111CellRollback.lean#L92)

### [Prescribed spanning path covers](../lean/p058-multipartite-paired-paths/README.md)

Three inequalities characterize disjoint spanning paths with prescribed pairs of endpoints in a complete multipartite graph. The equal-part cutoff assumes t≥3 and m≥2. The balanced K_m,m cutoff uses total endpoint balance; the separately sufficient individually cross-part pairing theorem assumes the same balanced graph and p>0. Neither condition is claimed sufficient for arbitrary unbalanced bipartite graphs.

[`P058.cover_iff`](../lean/p058-multipartite-paired-paths/P058Criterion.lean#L176)

### [Claw-free forbidden-pair connectivity and flow](../lean/p074-claw-seed-bound/README.md)

The no-claw/no-induced-2K3 minimum-degree-three graph class has native fixed-orientation all-boundary ZMod3 connectivity and ordinary integer NZ3 at order at least 55, with an exact local degree-three-triangle obstruction-size bound 12. The known Li–Liao truncated tetrahedron at order12 is prior; only local obstruction size is sharp. Universal least sufficient thresholds are in [13,55], not claimed optimal or equal.

[`P074.order_ge55_original_z3_connected`](../lean/p074-claw-seed-bound/P074OrientedFlow.lean#L91)

### [Finite tree-host far-apart minor packing](../lean/p088-tree-host-minor-packing/README.md)

For a finite tree host and a finite connected pattern H, either k native H-minor models are pairwise strictly farther than d, or fewer than k centers of radius ceil(d/2) hit every such model. Only tree hosts and connected patterns are asserted. Every native branch-set model is quantified; the general planar problem and radius optimality are not claimed.

[`P088.tree_host_minor_alternative`](../lean/p088-tree-host-minor-packing/P088MinorOriginal.lean#L49)

### [Cut compression and sharp terminal incidence cover cost](../lean/p060-cut-compression-incidence-cover/README.md)

Exact compression preserves actual cut incidence; sharp terminal incidence cover cost sum min(i,s) and a max-degree-two incident bound. Prior compression/reversal credited; no full linear arboricity claim. Actual low-row union/intersection compression preserves degree and incident cardinal information for the original cut incidence. For the specified terminal family, the sharp incidence cover cost is the sum of min(i,s) over i=1 through r; diagonal matching gives the sharp lower bound. An arbitrary subgraph of the compressed domain of maximum degree two has at most 2r incident edges. Chen, Folz and Shan Lemmas 2.4 and 2.5 already give compression and reversal in their proof; this formalizes the stated incidence bounds and sharp cover cost, not reversal of a linear-forest partition, sharp forest edge count or the full linear arboricity conjecture.

[`P060.original_compressed_bound`](../lean/p060-cut-compression-incidence-cover/P060Original.lean#L150)

### [Fixed published Eser 545 Schur edit obstruction](../lean/iar-schur6-545-edit47/README.md)

Every Schur-free six-coloring of 1 through 546 differs from the fixed known Eser 545 witness at at least 47 old positions, also up to injective relabeling. Fixed-seed obstruction, not a new Schur record, global S(6) bound, or sharp edit radius.

[`SchurEdit.ese545_edit_lower47`](../lean/iar-schur6-545-edit47/IARSchurEditTerminal.lean#L76)

### [Petersen is not recognizable by ordinary adjacency spectrum](../lean/iar-petersen-rs/README.md)

Explicit simple 11-vertex integer-cospectral host pair, induced canonical Petersen in A but none in B. Complete concrete IAR Petersen case; no general Barranca characterization, minimum, priority or IAR submission.

[`IARPetersen.petersen_not_RS`](../lean/iar-petersen-rs/IARPetersenTerminal.lean#L12)

### [Fixed Rosin QDM seventh-column obstruction](../lean/iar-mols22-fixed-qdm/README.md)

The published fixed 23×6 quasi-difference matrix over Z/21 admits no seventh column with the specified shared-residue permutations. No arbitrary QDM, MOLS upper bound or IAR improvement/score.

[`IARQDM22.fixed_seed_no_seventh_column`](../lean/iar-mols22-fixed-qdm/IARQDM22Terminal.lean#L69)

### [Geodetic graph clique separator implications](../lean/opl362-geodetic-clique-separator/README.md)

Native geodetic graphs: two separated multi-attached exterior regions impossible; preconnected single-vertex complements imply preconnected clique complements, connected if nonempty. Classical related separator implication, not general Ore characterization, named 2-connectivity equivalence or priority claim.

[`GeodeticClique.no_clique_separator_of_delete_vertex_preconnected`](../lean/opl362-geodetic-clique-separator/OPL362NoCliqueSeparator.lean#L97)

### [Arbitrary-colour monochromatic reachability versus rainbow cycles](../lean/fc-devos-rainbow-cycle-counterexample/README.md)

Explicit six-vertex four-colour tournament with no rainbow directed cycle of any length and no monochromatic source; extends to every order n at least six. Refutes the second arbitrary-colour question, not the three-colour Sands–Sauer–Woodrow conjecture; no priority, minimality or upstream acceptance.

[`FCDeVos.refute_original_question`](../lean/fc-devos-rainbow-cycle-counterexample/FCDeVosOriginal.lean#L23)

### [Sands–Sauer–Woodrow small strict cycles and seven-vertex words](../lean/fc-ssw-strict-small-cycles/README.md)

No strict asymmetric reachability three- or four-cycle with any colours; a strict five-cycle requires five distinct forward step-two diagonal colours, attained by a five-colour witness; no strict six-cycle with at most three colours in arbitrary ambient tournaments. Every nonempty finite tournament on at most six vertices with three colours and no rainbow directed triangle has a monochromatic source. For the complete seven-vertex tournament only the exact labelled cycle words 0000011 and 0000121 are refuted. The normalization interface remains conditional; no concrete coverage, full seven-cycle exclusion or general SSW conjecture. The prior asymmetric-closure three-cycle observation is credited; historical ABI migration is not new mathematics, no priority claim. This is the first question, distinct from DeVos's second arbitrary-colour question.

[`FCSSWSeven.small_tournament_source`](../lean/fc-ssw-strict-small-cycles/FCSSWSevenSource.lean#L164)

### [One-edge nearest neighbor in recursive separation-query graphs](../lean/q810-separation-query/README.md)

For finite labelled graphs admitting a supplied recursive split certificate with subsingleton leaves and nonempty complete-join or no-cross-union shores, and at least two labels, a nearest distinct graph among all distinct comparison graphs is attained by one unordered edge toggle. Actual native separation-query metric, restriction, internal join, cross-deletion geometry/count and union metric transport. Scoped positive result for Harviainen–Parviainen–Sharma Conjecture 1. Prior chain Theorem 2, classical decomposition, and the 5 October 2026 endpoint criterion, complete-multipartite overlap and reported n=2–7 checks credited (not independently reproduced). No all-minimizer characterization, general cograph/P4-free equivalence, full Conjecture 1, Bayesian DAG Conjecture 2 or exact numerical nearest-distance recurrence; no first-priority claim.

[`Q810.original_closest_on_recursive_family`](../lean/q810-separation-query/Q810Recursive.lean#L58)

### [Exact finite arithmetic certificates for ideal-width tree drawing](../lean/opl168-ideal-width-integer-certificates/README.md)

For supplied finite parent/order relations and fixed integer x in a positive width interval, a rational ideal geometry exists iff a bounded integer-height grid exists, with factorial bound n! max(1,W−1)^(n−1); exact six geometric constraints and finite decidable verification. Earlier algebraic, width-two rank and all closed intersection scopes retained. No tree encoding/combinational validity or polynomial bit-complexity verification or NP classification. Fixed relations and positive width only; not full unrestricted drawing problem.

[`OPL168.rationalGridDecidable`](../lean/opl168-ideal-width-integer-certificates/OPL168FiniteVerifier.lean#L198)

### [Matrix-free conditional one-edge extension obstruction](../lean/iar-chung-matrix-free-conditional-template/README.md)

An arbitrary Fin50 reference satisfying explicit arms, satellite-pair and bridge premises cannot have a symmetric monochromatic-triangle-free Fin51 extension differing by at most one unordered old edge. Conditional only; no existence of reference, fixed seed data, global Ramsey bound or IAR score.

[`IARChung50.Template.no_one_edit_of_reference`](../lean/iar-chung-matrix-free-conditional-template/ChungTemplate.lean#L176)

### [Local tournament arc reversal and directed simple cycles](../lean/fc-adam-tournament-local-reversal/README.md)

Under the stated out-/in-neighbourhood inclusion conditions, reversing the given arc in a finite tournament does not increase the total number of directed simple cycles over all lengths, and strictly decreases that total when the specified directed triangle exists. Local transfer only, no existence of such an arc or full Adam tournament conjecture. Prior directed-graph counterexamples credited; no priority.

[`FCAdamLocal.local_cycle_nonincrease`](../lean/fc-adam-tournament-local-reversal/FCAdamLocalCount.lean#L65)

### [Complete multipartite connectivity, path removal and edge toughness](../lean/fc-multipartite-path-removal-toughness/README.md)

Two original questions share one dependency development: complete multipartite graphs have exact k+3 threshold for the stated induced-path removal property (k≥2); for a dominating edge, deletion preserves t-toughness exactly under the stated separator condition, specialized to the precise complete multipartite threshold. Lovász threshold only complete multipartite graphs, not arbitrary graphs. MO210811/Kriesell general conjecture not solved; original t-toughness remains prerequisite. No priority or independent first-discovery claim.

[`FCLovaszMultipartite.multipartite_threshold_isLeast`](../lean/fc-multipartite-path-removal-toughness/FCLovaszMultipartiteSharp.lean#L115)

### [Capped Sullivan feedback bound for finite digraphs](../lean/fc-sullivan-mixed-cycle-local/README.md)

For m >= 6, OriginalFree finite digraphs with at most m-1 non-neighbours per vertex satisfy the original Sullivan directed-deletion feedback inequality, with the exact gamma count and coefficient. Earlier local, strongly connected and middle-cut scopes are retained. Conditional capped subclass only, not unrestricted Sullivan or priority.

[`FCSullivanGraph.original_sullivan_capped_variant`](../lean/fc-sullivan-mixed-cycle-local/FCSullivanGraphFeedback.lean#L63)

### [A dangerous acyclic one-tail reference graph](../lean/opl154-one-tail-dangerous-graph/README.md)

Literal List Nat × Nat graph appends one index with source-index cutoff: dangerous, acyclic, exact incoming cutoff, outgoing injectivity and strict fibre nesting. No formal finitary-minor/countability/twin result or full original resolution; prior Zeng credited.

[`OPL154.dangerous_one_tail`](../lean/opl154-one-tail-dangerous-graph/OPL154OneTailGraph.lean#L58)

### [Complete sorted coordinate-spread spectrum for q-Fano local constraints](../lean/opl163-qfano-spread-partial/README.md)

Exact 35 XOR lines and all 56 spreads of the given sorted coordinate-mask model; the good counts for increasing pairwise-disjoint triple and quadruple spreads are 2 or 7, with both witnessed. All label rows checked. No general abstract-isomorphism transfer, histogram claim, q-Fano existence or alpha bound.

[`OPL163.search_eq`](../lean/opl163-qfano-spread-partial/OPL163SpreadData.lean#L183)

### [Revised ST bounded four hubs and conditional native hub detour](../lean/fc-st-four-hub-local/README.md)

Earlier at-most-four attached-vertex result retains its exact scope. For supplied finite degree-two direct-cycle state, symmetric loopless actual legs, protected seam, parity conditions and injective embedding, exact labelled nonclosing involution and finite closing parity yield a second closure with a hub; expanding and removing the seam yields a longer same-endpoint simple graph path containing the embedded vertices of the supplied S-state and at least one embedded hub. The theorem does not identify that S-state with the support of the supplied comparison path P. If every vertex of P is in the embedded S-set, it also certifies preservation of all P vertices. Not a proof that the needed direct-cycle state and parity subgraph arise from an arbitrary original path; not unrestricted revised ST.

[`IndependentSTHubFresh.literal_parity_detour`](../lean/fc-st-four-hub-local/IndependentSTHubFresh.lean#L14)

### [Conditional incidence, matchings and exact 42 low triangles for Cover(19,4,3)](../lean/iar-cover-19-4-3-critical-profile/README.md)

A hypothetical 257 four-block triple cover on 19 points has the earlier exact critical degree/pair profile and two gap matchings; the residual low graph is decomposed into repeated low triangles with unique completion per edge, and exactly 42 increasing repeated-twice low triples. Necessary conditions only, not a 257-block construction, impossibility or optimum.

[`IndependentCover1943LowCountFresh.literal_42`](../lean/iar-cover-19-4-3-critical-profile/IndependentCover1943LowCountFresh.lean#L5)

### [Native quotient-field, rank-minimum and matrix certificates for a q-matroid direct-sum subproblem](../lean/opl144-native-finite-bit-code-certificates/README.md)

Native degree-11 and degree-13 quotient fields, rank minimum and actual 2×8 matrix representations for the fixed U_{1,4}(2) sum. The catalogue also records five independent degree-nine finite bit-code assertions. The fixed sum's minimum extension degree 8 is known from Alfarano et al., Corollary 4.2 and Theorem 4.4(1). The degree-nine bit-code checks do not settle native field transport or degree-nine representation/exclusion; general direct-sum representability remains open.

[`OPL144.matrix_representation13`](../lean/opl144-native-finite-bit-code-certificates/OPL144MatrixAudit.lean#L21)

### [Six longest paths with empty intersection in a parametric graph family](../lean/opl181-longest-path-intersection/README.md)

For each nonnegative integer t, a connected native SimpleGraph with 192+3t vertices and 200+3t edges has longest paths of length 138+2t, and minimum empty-intersection obstruction size six. Kernel verification of an independently reweighted Agarsky construction, extending its three pendant tips. Prior k=6 refutation, earlier 192-vertex case, prior infinite subdivision family and related fixed-core arm variation credited. No minimality/priority, exact total count or k=3,4,5 claim.

[`OPL181.pendant_native_counterexample`](../lean/opl181-longest-path-intersection/OPL181PendantTerminal.lean#L85)

### [WOWII40 path-cover and induced-forest bounds in restricted graph classes](../lean/fc-wow40-path-cover-forest/README.md)

The literal p+b+1≤2f and ceiling inequality hold for finite connected nontrivial conventional cacti and even-hole-free graphs, and more generally whenever b≤f+1, including graphs whose one-vertex deletion is even-hole-free. The connected endpoint strengthening gives f≥p+2 when p≥2. Exact original quantities and restricted graph hypotheses only; no unrestricted WOWII40, priority or first-discovery claim. Prior source and Apache-2.0 notices retained.

[`FCWOW40ApexEvenHole.apex_even_hole_free_original_ceiling`](../lean/fc-wow40-path-cover-forest/FCWOW40ApexEvenHole.lean#L78)

### [Local Gallai conditions and longest-path transversals](../lean/opl179-gallai-local-transversal/README.md)

For a finite graph, a deletion set retaining a nonisolated vertex and hitting every edge between its non-neighbors yields a transversal of all native longest paths of size at most the deletion-set cardinality plus one. Guarded sufficient conditions and deletion bound; no solution of the general connected P5-free Gallai question, optimality, or historical priority.

[`OPL179.antiNeighborhood_cover_transversal`](../lean/opl179-gallai-local-transversal/OPL179Deletion.lean#L74)

### [Fixed-inversion monotonicity in a guarded high-inversion strip](../lean/opl295-high-inversion-strip-count/README.md)

For k ≤ tri n, 2 ≤ m, m−1 ≤ n ≤ tri m and m*(tri n−k+1) ≤ n+1, the finite number of length-n 1324-avoiding permutations with k inversions is at most the corresponding number for n+1. Exact guarded high-inversion strip only; no unrestricted monotonicity, asymptotic growth-rate bound or priority claim.

[`OPL295.fixed_inversion_strip_card_le`](../lean/opl295-high-inversion-strip-count/OPL295StripCard.lean#L42)

### [Erdős 396 prime-power carry and factorial-window demands](../lean/fc-erdos396-prime-power-factorial-window/README.md)

Under literal prime-power and window guards, exact central-binomial valuation split and descending-factorial valuation formula yield necessary prime-power demand inequalities for a proposed witness. Local necessary conditions only; original existential divisibility remains open. Pomerance and previous ordinary carry/barrier results credited.

[`FCErdos396Blocks.supply_prime_power_split`](../lean/fc-erdos396-prime-power-factorial-window/FCErdos396Blocks.lean#L54)

### [Projective orbit termination in the F15 algebra](../lean/p037-projective-orbit-termination/README.md)

Original F15 projective orbit over any field, nonzero parameters: termination iff s has two-power order. Native finite controls; not general Engel, nil or Albert. For any field K, on the specific original F15 projective orbit with nonzero r,s,k,l, starting from the scaled initial state, termination is equivalent to existence of d with s^(2^d)=1. This proves the exact projected orbit criterion in the specified family, with perpetual F7 and finite F3/F5/F17 controls. Not a general Engel, nil, Albert or full original conjecture statement; no generic first-zero timing theorem.

[`P037Orbit.original_projective_terminates_iff`](../lean/p037-projective-orbit-termination/P037OrbitTermination.lean#L53)

### [Exact symmetric generating diameter of SL(2,F3)](../lean/p042-sl23-diameter/README.md)

Over inverse-closed generating sets of the 24-element group SL(2, F₃), the largest word diameter is four. The result is for this fixed group. It gives an extremal example without classifying all maximizers.

[`SL23Research.worst_symmetric_diameter_exact`](../lean/p042-sl23-diameter/P042SL23Terminal.lean#L98)

### [Finite supported repetition and kite itinerary bounds](../lean/pc691-finite-outer-billiard-repeat/README.md)

Finite fixed supported word repetition endpoint equivalences and nonstrict mass bound, including exact kite repetition for all real 0<A<1. This finite local itinerary verification does not imply the original fixed m≥4, Lebesgue-almost-everywhere single-orbit unboundedness assertion for strictly convex polygons; known irrational kite results credited.

[`PC691.kite_repetition_exact`](../lean/pc691-finite-outer-billiard-repeat/PC691KiteRepeat.lean#L54)

### [Outward-permutive cellular automata: finite words and conditional cylinder-law oscillation](../lean/opl180-outward-permutive-temporal-words/README.md)

Exact finite temporal trace bijection and product weights; for a supplied native measure finite-joint cylinder law, nondegenerate weights yield the finite word bound and simultaneously at every integer site almost-everywhere both values arbitrarily late. Conditional cylinder law; no verified canonical infinite-product identification or unrestricted density classification.

[`OPL180Prob.symmetric_bernoulli_cylinders_ae_both`](../lean/opl180-outward-permutive-temporal-words/OPL180CylinderOriginal.lean#L28)

### [Standard Archimedean order unitization and KB regularity](../lean/p105-aou-regularity/README.md)

Explicit standard AOU gauge; for the stated Banach lattice structure KB iff sequential regularity, implies arbitrary directed-net and antitone-infimum-zero convergence. No full Problem7.3. For a complete normed additive commutative lattice group with solid norm and ordered addition, the explicit relation and gauge give the order-unit interval gauge, and correspond to standard Archimedean unitization of real Banach lattices with their standard real scalar structure. KB iff convergence of increasing upper-order-bounded sequences. KB implies convergence of arbitrary nonempty directed increasing upper-bounded nets and gauge convergence to zero for decreasing infimum-zero nets. Actual positive cone distance, interval gauge and real scalar controls. Prior van Dobben de Bruyn construction and Gluck regularity/Levi sequence-net equivalence credited. No order continuity implies KB claim, full JB classification, unitization universal-property construction, or complete Cevik Problem7.3 solution.

[`P105.standard_regular_seq_iff_KB`](../lean/p105-aou-regularity/P105UnitizationRegular.lean#L142)

### [Conditional discrete honeycomb factors](../lean/p045-conditional-honeycomb-factors/README.md)

Conditional auxiliary finite scalar refinement of the original radical factor, sharp for the abstract numerical hypotheses only. Finite side-count and area input assumptions; abstract sharp examples are not geometric realizations. No established implication to the original tiling, topology or real-limit theorem.

[`P045.finite_factor0`](../lean/p045-conditional-honeycomb-factors/P045FiniteFactor.lean#L153)

### [Critical Potts one-step Hamming obstruction](../lean/pc653-critical-potts-hamming/README.md)

Exact finite one-step critical four-state Potts Hamming obstruction for an explicit neighboring configuration pair, every output coupling. No global W1 equality, continuous-time or mixing result, or full problem PC-653.

[`PC653.critical_hamming_obstruction`](../lean/pc653-critical-potts-hamming/PC653TorusMoment.lean#L243)

### [Indexed subword spectra and original term symmetry](../lean/p113-indexed-subword-spectra/README.md)

Substantive source-facing appendix term-symmetry progress: exact binary indexed-subword low-order length spectra and divisibility, ternary support parity, and original constant-free term arity/modulus symmetry including the exact order-two spectrum. Third order fails for even arity at least eight and all arity at least fourteen for height at least three; arity seven middle projection succeeds for modulus at least 36. No odd9/11/13 or full CSP Question1/general order spectrum.

[`P113Ternary.original_global_order_two_exact`](../lean/p113-indexed-subword-spectra/P113GlobalTwoExact.lean#L93)

### [Finite adaptive linear range parity](../lean/p112-adaptive-linear-range-parity/README.md)

Auxiliary finite adaptive linear-read affine-fibre ambiguity proof and fixed-site inclusive rectangle parity adapter. No dynamic update/query cost theorem or lower-bound advance on Ko Question 1.4; standard parity-decision-tree mechanism, not general nonlinear or randomized cell-probe complexity.

[`RangeParityLinear.uniform_ambiguous_bound`](../lean/p112-adaptive-linear-range-parity/RangeParityAmbiguityBridge.lean#L34)

### [Exact reset threshold in a 13-state circular one-point idempotent subfamily](../lean/iar-cerny13-simple-idempotent/README.md)

For ZMod13 with a(q)=q+1 and b changing only 0 to d, nonzero d has shortest reset word length 12+11(13-d.val); d=0 is nonsynchronizing. Specific family only; general binary 13-state conjecture remains open and no IAR submission or priority.

[`IARCerny13Simple.exact_reset_threshold`](../lean/iar-cerny13-simple-idempotent/IARCerny13SimpleTerminal.lean#L24)

### [Exact finite suffix–prefix avoiding profile at word length two](../lean/fc-suffix-prefix-length2-exact/README.md)

For every finite alphabet size q, length-two avoiding families with sizes a,b exist exactly when an integer x satisfies the stated finite inequalities, including the full-word overlap. Exact finite length-two profile only; general original solved by Zakharov, no first-discovery or general-length claim.

[`FCSuffixPrefixTwo.exact_pair_profile`](../lean/fc-suffix-prefix-length2-exact/FCSuffixPrefixTwoAttainment.lean#L105)

### [Finite periodic color rows and labelled cyclic tables](../lean/pc3531-near-saturated-periodic-rows/README.md)

Supplied saturated and near-saturated finite winding lifts; exact row defect, pair compatibility, cyclic table count, column winding and guarded labelled double-near count 3 M choose(L+M-1,M). A related auxiliary finite model: labelled periodic Z/3 row tables with supplied winding lifts; no established implication to the original d>=3 infinite homomorphism-height Gibbs-measure classification, its ergodicity hypothesis or the exhaustiveness of a shift orbit.

[`PC3531.doubleNear_table_closed_count`](../lean/pc3531-near-saturated-periodic-rows/PC3531DoubleNearCount.lean#L107)

### [Finite signed Kempe connectivity cardinal identity](../lean/pc1540-finite-signed-kempe-cardinality/README.md)

For arbitrary finite symmetric relation and all proper Bool×Bool color maps, exact 4 times same-colour count minus total equals 3 times the difference of connected equal/connected opposite counts. One-edge signed versus unsigned witness. Actual finite count even when sample empty, not infinite-volume, torus, exponent, score or priority. Normalization only when sample nonempty.

[`PC1540.finite_count_identity`](../lean/pc1540-finite-signed-kempe-cardinality/PC1540Correlation.lean#L217)

### [Fixed binary code whole-coset replacement obstruction](../lean/iar-binary22-fixed-coset/README.md)

Deleting any entire eight-word coset from the specified published 64-word length-22 code leaves exactly the original deleted eight as possible compatible replacements. No arbitrary deletion, two-coset, global A(22,10), new record or IAR score.

[`IARBinary22.fixed_coset_replacement_iff`](../lean/iar-binary22-fixed-coset/IARBinary22Terminal.lean#L25)

For a new check, record the workflow run, group, commit and whether it reused compiled dependencies. See [verification limits](../README.md#verification) and [upstream terms](../NOTICE.md).
