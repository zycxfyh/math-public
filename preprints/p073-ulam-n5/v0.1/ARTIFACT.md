# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/4b8c4d25f41b74a3bc9ee7fc47c2f43632e25d97/lean/p073-ulam-n5)
contains 77 accepted native Lean proof source modules (56 base + 21 classification). The prior base-only proof is preserved at [its original commit](https://github.com/zycxfyh/math-public/tree/f3d427699024e776902d2fa967e80d379cde5f6a/lean/p073-ulam-n5); the full classification is now included at the immutable revision above.
Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b),
Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.

- [Original maximum outside both lifted-ball types](../../../lean/p073-ulam-n5/UlamLCS.lean)
- [Complete original normalized extremizer catalogue](../../../lean/p073-ulam-n5/UlamClassResult.lean)
- [Exactly four symbol-relabeling classes](../../../lean/p073-ulam-n5/UlamOrbitDistinct.lean)
- [Exact 180 global and 27 identity-containing extremizers](../../../lean/p073-ulam-n5/UlamGlobalCount.lean)
- [Exact orbit incidence/count proof](../../../lean/p073-ulam-n5/UlamOrbitCount.lean)
- [Independent original classification audit](../../../lean/p073-ulam-n5/AuditUlamClass.lean)

- [Exact source manifest](../../../lean/p073-ulam-n5/SHA256SUMS), SHA-256 `127082b73042bec2000fc34d0ade4b9a07b8034787251959de564c32addf79fc`.
- [Recorded native qualification and archive digests](../../../lean/p073-ulam-n5/VERIFICATION.md).
- [Replay instructions](../../../lean/p073-ulam-n5/README.md) and [driver](../../../lean/p073-ulam-n5/replay.sh).

Exact finite case n=5,d=2 only. The original unrestricted diameter-two family includes cylinders of size 20. The previous Example 2 already supplies size 18; the full non-lifted-ball classification gives four symbol-relabeling classes, 27 identity-containing and 180 labeled families. No reversal/inversion quotient or n=6/general result.

The recorded qualification is the earlier exact native proof run,
not a new execution of the public checkout.
