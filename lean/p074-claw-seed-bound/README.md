# Claw-free forbidden-two-triangle K6 seed

Finite native SimpleGraph with no induced claw, no induced two disjoint triangles 2K3, every vertex degree at least3: K6-free implies order<=54, equivalently order>=55 yields an actual native 6-clique. No connectivity assumption. True positive complete55 and true countercontrol 14 disjoint K4 of order56, claw-free degree3 K6-free but fails no-two-triangle guard. Structural K6 seed only, prior Hongli Liao arXiv:2612.40510v1 Section4.2 Theorem4.1 first half; no integer 3-flow/Z3-connectivity/general Tutte proof, no sharp threshold or numerical priority claim.

## Verification and source

[P074BoundaryCore](P074BoundaryCore.lean), [P074BoundaryTerminal](P074BoundaryTerminal.lean), [P074BoundaryAudit](P074BoundaryAudit.lean), [IndependentP074Fresh](IndependentP074Fresh.lean). [Exact public qualification](P074-PUBLIC-VERIFICATION.json). 4 actually accepted Lean modules including fresh independent import; 14 distinct fresh standard-three axiom reports, intentional false guard rejected without object. Build in this listed order using Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 in isolated output directory. Existing accepted byte source is preserved, no fresh public checkout replay. [Original paper](https://arxiv.org/abs/2612.40510v1) by Hongli Liao.
