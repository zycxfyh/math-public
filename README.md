# Mathematics research — public proofs

An incremental public record of mathematical research. Each entry contains
its exact statement, source attribution, pinned Lean proof and verification
evidence.

AI agents contributed to the research and proof development. The recorded
machine verification is not independent human mathematical or authorship
review.

[Contents and prior work](CONTENTS.md) · [Formalization metadata](lean/formalization.yaml) ·
[Attribution and licensing](NOTICE.md)

## Verification

[GitHub Actions](.github/workflows/lean.yml) checks the source manifests and
selects proof groups for each pull request. Each selected group checks the
names, defining modules and exact axiom sets of its listed declarations.
LeanChecker replays their exported dependencies with Lean's own kernel.
The [replay guide](ci/README.md) explains the compiler pins, cache and
how to request a build from source.

The [full public run](https://github.com/zycxfyh/math-public/actions/runs/52513422060)
covered 30 proof groups and 561 declarations. Subsequent checks for
[P029](https://github.com/zycxfyh/math-public/actions/runs/52532871772/job/162530724212),
[Erdős #962](https://github.com/zycxfyh/math-public/actions/runs/52533608974/job/162533207161),
[P070](https://github.com/zycxfyh/math-public/actions/runs/52534688152/job/162536919442) and
[P065](https://github.com/zycxfyh/math-public/actions/runs/52535328084/job/162539163181)
brought the [reviewed catalogue](https://github.com/zycxfyh/math-public/blob/9f470dc2b3a95d6a3367e70ab9db2c97a5f6d0f0/lean/formalization.yaml)
to 638 declarations. These are dated checkpoints. The manifests and
catalogue on the branch being checked determine each new run.

The original verification receipts describe their respective releases.
The public workflow builds directly from the sources, separately from
the manual scripts. The repository excludes compiled objects, private
logs, transcripts and upstream library trees.

## First result

- [Sharp onset for the normal (6,5) monotonic sequence game](preprints/hughes-normal65-onset/README.md):
  the least eventual winning threshold on finite decks is 19, and size 18
  is a draw. [Lean proof](lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean)
  and [independent original-statement consumer](lean/hughes-normal65-onset/IndependentAudit.lean).

## Second result

- [The non-cancelling intersections height boundary](preprints/nci-height-boundary/README.md): original height ≤3 positive theorem and separately verified height-four counterexample formalization (known mathematical refutation). [Height three](lean/nci-height3/) · [Height four](lean/nci-height4/).

## Third result

- [Abelian Cayley extrema for Erdős #934](preprints/erdos934-abelian/README.md): exact edge maxima 42 (degree ≤4) and 114 (degree ≤6), two isomorphism classes per degree in the restricted family.

## Fourth result

- [Zelinsky’s nine-prime cases](preprints/zelinsky-nine-prime/README.md): strict bound with 3 absent; all hypothetical remaining counterexamples start with one of three prime pairs.

## Fifth result

- [Faithful trace and normalization conductor](preprints/p031-faithful-trace/README.md): original Weaver Q5.1 equality and exact dimension-one Q5.2 maximum dichotomy.

## Sixth result

- [Localization of finitely generated IMM modules](preprints/p028-imm-localization/README.md): explicit negative answer to original Problem 9.2, even over a Boolean coefficient ring; arbitrary finite rank d≥2 with exact endomorphism localization codimension d²−1.

## Seventh result

- [Nonnegative quadratic plenary maps](preprints/p033-positive-quadratic/README.md): sharp degree bound, graph criterion and exact principal rank for the explicit chain family.

## Eighth result

- [Exact hyperplane covers of the real four-cube](preprints/p064-exact-cover4/README.md): ec(4)=4 and exactly the sixteen missing-singleton targets attain it.

## Ninth result

- [Vertex-deletion perfect matchings](preprints/lovasz-deletion-matchings/README.md): exact minimum seven for three tests, complete three-root basis classification, and four tests have exact minimum counterexample order thirteen; exactly three graph isomorphism classes at that order with roots preserved up to permutation, exactly 39 classes retaining deletion test indices, and exact maximum five high-degree vertices, with sharp high-vertex counts at orders 5, 7, 9 and 11. For bipartite r=1, exact all-order high counts and a full basis-to-Greg-tree equivalence with sharp maximum order.

## Tenth result

- [Erdős #962 and the 209 plateau](preprints/erdos962-finite/README.md): k(N) = 209 exactly from 9,176,328 to 11,687,024, then 238 at 11,687,025. Includes the near-critical histogram at ten million.

## Eleventh result

- [Erdős #938 powerful numbers](preprints/erdos938-finite/README.md): exact 343,536 powerful numbers and no internal consecutive AP3 in the stated interval.

## Twelfth result

- [Prescribed odd-degree spanning trees](preprints/wang-wu-ore-trees/README.md): alternative local proof and exact lawful route bound, with a conditional charged-work estimate.

## Thirteenth result

- [Higher-connectivity clique-isolation families](preprints/p076-connected-isolation/README.md): exact native vertex and edge connectivity formulas and total isolation in explicit uniform/heterogeneous families of unbounded order; exact attained order saving q−1 inside the specified family comparison, and exact general large-edge-threshold order within the heterogeneous family; exact low-edge local and fixed-total results, with a strict fixed-total imbalance counterexample.

## Fourteenth result

- [Five- and six-symbol Ulam anticodes outside lifted balls](preprints/p073-ulam-n5/README.md): exact maximum eighteen for diameter two, complete four-class symbol-relabeling classification, 27 normalized and 180 labeled extremizers for n=5; for n=6, maximum 24, 16 normalized, four classes of 120 and 480 labeled extremizers.

## Fifteenth result

- [Faithful IMM modules over split rings with three-dimensional radical](preprints/p029-imm-split3/README.md) have an explicit fixed-ring classification over any field. For finite fields of orders 2, 3 and 4 the class counts are 107, 405 and 1,451.

## Sixteenth result

- [Exact small matching-count comparison depths](preprints/p020-matchcount/README.md): finite minimax table for n=2,4,6, every target rank and feasible count; for arbitrary m≥2 with k=2 and announcement r=1, exact feasible-path cost m, also for ordered top-two output. For r=0 the exact native feasible-path selection count is 2m+ceil(log2 m)-2; the same exact count holds for native ordered top-two output; ordinary rank-two cost 2m+ceil(log2 m)-1 gives worst-announcement saving exactly one. At full-pair announcement r>0, k=2r<=m, conditional representative-selection exact cost C gives announced bounds C+1 to C+r. General uniform asymptotic question remains open.

## Seventeenth result

- [Wild-matching Ramsey stability](preprints/p062-wild-matching-stability/README.md): original natural-density stability for nonbipartite matching-immune graphs, and full pointwise stability for their apex-forest subfamily; explicit finite ordinary transfer and pointwise stability for leaf and universal-role amalgamated extensions.

The matching-count result additionally has a native full-pair lower C+2 for r>=2, with exact rank-four selection cost C+2 (eight keys: six).

## Eighteenth result

- [Rank-five monogenic principal train algebras with a codimension-one square-zero ideal](preprints/p036-rank5-squarezero/README.md): actual Gonshor canonical basis after algebraic closure under the specified stable square-zero ideal hypothesis, characteristic different from two and three; general Question 5.13 open.

## Nineteenth result

- [Literal P-free comparison without integers](preprints/p077-pfree-without-integers/README.md): native generic ordinary-form theorem, singleton zero eligible set and outcome-only comparison; mathematical application to original Open Problem 4.1, separate uncompiled exact original library interface.

## Twentieth result

- [Strict oriented diameter of Abelian Cayley graphs without involution generators](preprints/p059-abelian-cayley/README.md): native strong orientation with walks of length l satisfying l*(degree+1)<3n in the specified finite generating inverse-closed Abelian family. Full odd-order Abelian base times every finite connected graph has the native weak floor bound. Hamiltonian assumption unnecessary in the proved classes; general conjecture open.

## Twenty-first result

- [Connected six-edge partitions of inflated bipartite cubic skeletons](preprints/p070-connected-six/README.md) proves sufficiency for the Section 6 replacement family. A separate [MIT construction](lean/p070-connected-six/threshold658/MIXED.md) gives cubic 3-connected counterexamples for every s ≥ 646 with 215s edges if 3 divides s and 219s otherwise. The optimal threshold remains open.

## Twenty-second result

- [Balanced partitions of bipartite graphs for finite real powers](preprints/p065-bipartite-profile/README.md): all-order all-k exact integer maximum via complete bipartite one-exception quota formula and native graph partition realizations; initial p=2 result on bipartite graphs, not general triangle-free. Subsequent native finite formula for every real p>=1 in the bipartite class, executable integer-power cast equivalence and positive-extremizer completeness, without arbitrary-real executable comparisons or infinity-norm claim. Closed tripartition values, exact extremizer shore lists, and the strict all-k versus tripartition gap at part sizes 6 and >=8 are also proved. For three equal parts the [exact minimum and three-candidate maximum](lean/p065-bipartite-profile/THREEPOWER.md) cover every finite real p ≥ 3 and every m ≥ 2.
