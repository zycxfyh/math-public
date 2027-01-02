# Finite adaptive linear range parity

[Original question](https://arxiv.org/abs/2612.38361v1). Young Kun Ko Q1.4; original mathematical subproblem cited, independently authored implementation and fixed-grid semantics only.

Finite deterministic adaptive linear-read transcript ambiguity bound and literal fixed-site inclusive rectangle parity adapter. The affine-fibre/target-flip argument belongs to the standard parity decision-tree framework (see [Direct Sums for Parity Decision Trees, CCC 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.16/LIPIcs.CCC.2025.16.html)). This is auxiliary formalization, not a new lower bound for Ko Question 1.4: the verified model has fixed sites and read-only transcripts, no dynamic insert/delete operation or update/query tradeoff. It does not cover general cell-probe complexity, nonlinear memory or randomized algorithms.

[Native terminal](RangeParityAmbiguityBridge.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). Exact accepted source only; 8 modules, 18 distinct audited declarations, standard axioms or subsets and zero sorry. Rejected controls are text only, excluded from successful build. Public clean replay is separately qualified.
