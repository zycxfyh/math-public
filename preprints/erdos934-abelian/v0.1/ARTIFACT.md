# Exact formal artifact

The immutable [proof tree](https://github.com/zycxfyh/math-public/tree/abe6098c7f05168e292ffcb0cc18461afcf5aa68/lean/erdos934-abelian)
contains 169 accepted native Lean proof source modules.
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc),
Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

- [Degree-four order, edge upper bound and maximizer classification](../../../lean/erdos934-abelian/proof/AbelianFourMainCandidate.lean)
- [Degree-six order, edge upper bound and maximizer classification](../../../lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean)

- [Exact source manifest](../../../lean/erdos934-abelian/SHA256SUMS), SHA-256 `66db5762c042874f68506539794cc0c504a535df75627ca6154081e9a25bb666`.
- [Recorded native qualification and archive digests](../../../lean/erdos934-abelian/VERIFICATION.md).
- [Replay instructions](../README.md) and [driver](../../../lean/erdos934-abelian/replay.sh).

The proof is for finite connected simple abelian Cayley graphs of maximum degree at most four or six, with line-graph diameter at most three. It does not establish the unrestricted Erdős question.

The recorded qualification is the earlier exact native proof run,
not a new execution of the public checkout.
