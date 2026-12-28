# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/9ab58d154b370e7cc44bae7cec939bd44c7a7c08/lean/p031-faithful-trace)
contains 20 accepted native Lean proof source modules.
Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b),
Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.

- [Original Question 5.1 (faithful trace equals normalization conductor)](../../../lean/p031-faithful-trace/OriginalWeaver.lean)
- [One-dimensional Question 5.2 (Hilbert-Samuel quotient maximum and unboundedness)](../../../lean/p031-faithful-trace/Q52HSMultiplicity.lean)

- [Exact source manifest](../../../lean/p031-faithful-trace/SHA256SUMS), SHA-256 `cd70f94947401e002f0b7a8d8101416f2441293bc82352b045c1e902a93f977b`.
- [Recorded native qualification and archive digests](../../../lean/p031-faithful-trace/VERIFICATION.md).
- [Replay instructions](../README.md) and [driver](../../../lean/p031-faithful-trace/replay.sh).

One-dimensional Noetherian local domain; no finite-normalization assumption for Question 5.1. The finite maximum of the actual quotient Hilbert-Samuel eventual constants exists iff normalization is finite, attained at ftr; otherwise the finite values are unbounded. An infinite-length quotient is not being assigned infinite ordinary Hilbert-Samuel multiplicity. Higher dimensions are not covered. The finite normalization case uses established prior trace-conductor results.

The recorded qualification is the earlier exact native proof run,
not a new execution of the public checkout.
