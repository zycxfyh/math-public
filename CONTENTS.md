# Results and exact scopes

| Result | Scope | Proof and replay |
|---|---|---|
| [Normal (6,5) finite-deck onset](preprints/hughes-normal65-onset/README.md) | Sharp eventual first-player-win threshold 19, size 18 draw; finite decks only | [Lean 4.35.0](lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean) · [Audit](lean/hughes-normal65-onset/IndependentAudit.lean) · [Replay](lean/hughes-normal65-onset/replay.sh) |
| [Non-cancelling intersections height boundary](preprints/nci-height-boundary/README.md) | Original height ≤3 positive theorem, independently verified height-four known refutation | [Height three](lean/nci-height3/Height3RawSubfamilies.lean) · [Height four](lean/nci-height4/Height4SharpDraft.lean) |
| [Abelian Cayley extrema for Erdős #934](preprints/erdos934-abelian/README.md) | Exact restricted maxima 42 and 114, two graph-isomorphism classes each | [Degree four](lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean) · [Degree six](lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean) |
| [Zelinsky’s nine-prime cases](preprints/zelinsky-nine-prime/README.md) | Exact no-3 theorem and three-pair necessary reduction; remaining pairs unresolved | [Base](lean/zelinsky-nine-prime/BaseResult.lean) · [Tail](lean/zelinsky-nine-prime/TailResult.lean) |
| [Weaver Q5.1 and one-dimensional Q5.2](preprints/p031-faithful-trace/README.md) | Faithful trace equals conductor; HS quotient maximum iff finite normalization, otherwise unbounded | [Q5.1](lean/p031-faithful-trace/OriginalWeaver.lean) · [Q5.2](lean/p031-faithful-trace/Q52HSMultiplicity.lean) |
| [IMM localization, Problem 9.2](preprints/p028-imm-localization/README.md) | Finitely generated faithful non-finitely-presented IMM module with non-IMM localization | [Original theorem](lean/p028-imm-localization/IMM28Final.lean) |
| [Nonnegative quadratic plenary maps](preprints/p033-positive-quadratic/README.md) | Sharp dimension bound, monic train criterion and exact chain-family rank; nonnegative fixed-basis rational coordinates | [Original theorem](lean/p033-positive-quadratic/OriginalTrainAnswer.lean) |
| [Exact covers of the real four-cube](preprints/p064-exact-cover4/README.md) | ec(4)=4, precisely sixteen extremizers; every other target at most three, arbitrary real coefficients | [Original theorem](lean/p064-exact-cover4/OriginalCover4.lean) |
| [Vertex-deletion perfect matchings](preprints/lovasz-deletion-matchings/README.md) | Exact minimum seven; 12 fixed-root/6 permutation basis classes; four-test exclusion through eight and existence at thirteen | [Matching](lean/lovasz-deletion-matchings/LovaszMatching.lean) / [Basis](lean/lovasz-deletion-matchings/LovaszBasisOriginalOrder.lean) / [Four tests](lean/lovasz-deletion-matchings/LovaszFourSevenAudit.lean) |
| [Erdős #962 at N=10^7](preprints/erdos962-finite/README.md) | exact finite maximum 209, unique start and full near-critical histogram | [Native proof](lean/erdos962-finite/Original962.lean) |
| [Erdős #938 powerful numbers](preprints/erdos938-finite/README.md) | exact 343,536 powerful numbers and no internal consecutive AP3 in the stated interval | [Native proof](lean/erdos938-finite/Count938Data/Result.lean) |
| [Prescribed odd-degree spanning trees](preprints/wang-wu-ore-trees/README.md) | Alternative proof of already-solved Wang-Wu problem, exact lawful route bound, conditional charged work | [Native route](lean/wang-wu-ore-trees/MathResearch/Rounds.lean) |
| [Higher-connectivity clique isolation](preprints/p076-connected-isolation/README.md) | Exact vertex/edge-connected construction families and block-model parameter optimization, no universal sharp upper bound | [Native families](lean/p076-connected-isolation/ConnectedExtremal.lean) |
| [Five-symbol Ulam anticodes](preprints/p073-ulam-n5/README.md) | Exact non-lifted-ball maximum 18 for n=5,d=2; stronger noncylinder upper, classification open | [Native LCS proof](lean/p073-ulam-n5/UlamLCS.lean) |
| [Fixed binary split IMM classification](preprints/p029-imm-split3/README.md) | 107 exact ordinary R-linear classes, all finitely generated faithful IMM modules over the fixed F₂ split square-zero rank-three ring | [Native full catalogue](lean/p029-imm-split3/SplitThreeOriginalFinal.lean) |

The [source catalogue](lean/formalization.yaml) records the precise
declarations, dependency pin and historical verification status.
