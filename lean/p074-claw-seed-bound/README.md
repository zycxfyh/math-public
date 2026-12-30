# Claw-free forbidden-two-triangle K6 seed

Finite native SimpleGraph with no induced claw, no induced two disjoint triangles 2K3, every vertex degree at least3: K6-free implies order<=54, equivalently order>=55 yields an actual native 6-clique. No connectivity assumption. True positive complete55 and true countercontrol 14 disjoint K4 of order56, claw-free degree3 K6-free but fails no-two-triangle guard. Structural K6 seed only, prior Hongli Liao arXiv:2612.40510v1 Section4.2 Theorem4.1 first half; no integer 3-flow/Z3-connectivity/general Tutte proof, no sharp threshold or numerical priority claim.

## Verification and source

[P074BoundaryCore](P074BoundaryCore.lean), [P074BoundaryTerminal](P074BoundaryTerminal.lean), [P074BoundaryAudit](P074BoundaryAudit.lean), [IndependentP074Fresh](IndependentP074Fresh.lean). [Exact public qualification](P074-PUBLIC-VERIFICATION.json). 4 actually accepted Lean modules including fresh independent import; 14 distinct fresh standard-three axiom reports, intentional false guard rejected without object. Build in this listed order using Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 in isolated output directory. Existing accepted byte source is preserved, no fresh public checkout replay. [Original paper](https://arxiv.org/abs/2612.40510v1) by Hongli Liao.

## Subsequent verified flow and obstruction scopes

### Upper scope

Finite native simple graph with no induced claw or induced two disjoint triangles 2K3 and every vertex degree at least 3, order at least 55: exists a fixed exact orientation which realizes every zero-sum ZMod3 boundary by nonzero labels on all its directed edges. The orientation is independent of the boundary; actual skew and orientation equivalence. This is the original Liao arXiv:2612.40510v1 Section 4.2 Theorem 4.1 type of conclusion at improved sufficient order 55, not an optimal threshold, integer lift or full original paper. Prior structural and K5 arguments credited.

[Exact qualification](P074-UPPER-PUBLIC-VERIFICATION.json). Native terminal(s): [P074.order_ge55_boundary_connected](P074NativeFlow.lean), [P074.order_ge55_original_z3_connected](P074OrientedFlow.lean).

### Lower scope

An actual triangle of three degree-three vertices obstructs ordinary zero modular flow. The concrete truncated tetrahedron (K4 with each vertex replaced by a triangle, order12) satisfies no claw, no induced 2K3 and minimum degree3 but has no ordinary zero modular flow or all-boundary connectivity. Within the specified forbidden-pair/min-degree class, the presence of a degree-three triangle forces order at most12, attained by this graph. The exact graph and ordinary no-flow obstruction were already established by Li and Liao arXiv:2612.40533v1 Section4.1 G9 (before subdivision) and Lemma2.2; the native certification and local obstruction-size bound are the scope, not first discovery or a general optimal threshold.

[Exact qualification](P074-LOWER-PUBLIC-VERIFICATION.json). Native terminal(s): [P074.trunc_no_zero_flow](P074TruncatedCounter.lean), [P074.degree_three_triangle_no_zero_flow](P074TruncatedCounter.lean), [P074.degree_three_triangle_order_le12](P074TriangleObstructionBound.lean).

### Integer scope

For ordinary zero boundary on a finite native simple graph and a given exact orientation, construct integer labels supported precisely on edges, in {−2,−1,1,2}, with integer divergence zero from nonzero modular ZMod3 skew flow, and conversely. This is the classical ordinary integer/modular equivalence credited to Tutte (Liao Section2.1 Lemma2.1; Li–Liao companion Lemma2.1). It does not identify ordinary integer NZ3 with all-boundary group connectivity. The prior order55 result gives ordinary integer NZ3 at order≥55; the same known 12-vertex graph and degree-three triangle obstruct ordinary integer NZ3. Exact elementary controls distinguish raw modular-zero but nonzero integer-divergence assignments. Thresholds for universal sufficiency in this class are between 13 and 55, not claimed optimal or equal.

[Exact qualification](P074-INTEGER-PUBLIC-VERIFICATION.json). Native terminal(s): [P074.integer_nz3_iff_mod3](P074IntegerReverse.lean), [P074.ordinary_oriented_integer_iff_mod3](P074IntegerReverse.lean), [P074.order_ge55_integer_nz3](P074IntegerFlow.lean), [P074.trunc_no_oriented_integer_flow](P074IntegerReverse.lean).

[Li–Liao companion, §4.1 p.22](https://arxiv.org/pdf/2612.40533v1#page=22); [classical equivalence and degree-three odd-cycle obstruction, p.5](https://arxiv.org/pdf/2612.40533v1#page=5). These three source scopes add 65 distinct standard-three declarations, with real negative controls and no fresh public checkout replay. Original seed scope above remains exact historical source.
