# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/844d3478fb1801fdabdb4f82c583775e5465fbd3/lean/zelinsky-nine-prime)
contains 30 accepted native Lean proof source modules.
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc),
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

- [Nine distinct prime factors, no factor three: strict original bound](../../../lean/zelinsky-nine-prime/BaseResult.lean)
- [All hypothetical remaining supports: three possible first prime pairs](../../../lean/zelinsky-nine-prime/TailResult.lean)

- [Exact source manifest](../../../lean/zelinsky-nine-prime/SHA256SUMS), SHA-256 `5013619717ec0a896c2e0e6e3556f1867c3c02c743b97e8831e68ce4b9dd802f`.
- [Recorded native qualification and archive digests](../../../lean/zelinsky-nine-prime/VERIFICATION.md).
- [Replay instructions](../README.md) and [driver](../../../lean/zelinsky-nine-prime/replay.sh).

The three remaining pairs are necessary conditions and remain unresolved. The gap-three condition applies to (3,7) and (3,11), not to (3,5).

The recorded qualification is the earlier exact native proof run,
not a new execution of the public checkout.
