# Exact formal artifact

The two endpoints use Lean 4.35.0, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Height three uses Lean core; height four uses the pinned public Mathlib
revision 56a005855ea17e0b0958f73ec801ae140b0a1679.

## Positive endpoint

- [Native original ambient set-family theorem](../../../lean/nci-height3/Height3RawSubfamilies.lean)
- [Source manifest](../../../lean/nci-height3/SHA256SUMS)
- [Replay driver](../../../lean/nci-height3/replay.sh)
- [Qualification and independent checker record, exact archive digests](../../../lean/nci-height3/VERIFICATION.md)

## Negative endpoint

- [Native exact height-four counterexample theorem](../../../lean/nci-height4/Height4SharpDraft.lean)
- [Source manifest](../../../lean/nci-height4/SHA256SUMS)
- [Replay driver](../../../lean/nci-height4/replay.sh)
- [Native qualification and exact archive digests](../../../lean/nci-height4/VERIFICATION.md)

The [version record](VERSION.md) links both immutable proof commits. The
height-three native and two independent checker receipts have distinct
scope from the height-four native qualification. These records do not
represent a new execution of the public checkout.
