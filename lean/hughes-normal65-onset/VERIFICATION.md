# Historical kernel evidence (28 December 2026)

The archived native run checked the original NormalWin/NormalLoss game.
It did not rely on an unverified search output or native computation oracle.
This is a selected non-private receipt, not a fresh public build report.

- Upstream commit: `6a5ced7edf8e6040d5bdf36c3a82533d00639279`
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Lean: `4.35.0` (Lean 4.35 toolchain)
- Verified source modules carried here: 445 (147 tail and 298 low/final).
- Source manifest SHA-256: `3da615ab2dcbdf6fe8f401545ac86d93ecfe0a17f2c383c837b8ae2ed7ecad8a`
- Verified proof leaves: 384, 128 per family.
- Certificate nodes: 22473 summed across families, not globally unique.
- Deduplicated child checks: 250756.
- Native final Lake build: 3587 jobs, exit 0.
- Independent direct statement import: exit 0.
- Negative witness test: wrong packed value 2065 rejected by kernel `rfl`.
- Final theorem source SHA-256: `a7136d1fa66f1b23ba962c66b51869bef5406a12d74c8dc0d22fb339b9ebc67f`.
- Independent audit source SHA-256: `f5ef31cc547dde5cafb5ed3dd6854656fcd00225bfd6fc267eaf2bdcbcddb514`.
- Original historical audit text SHA-256: `131033b882713ca0d590cfac3d88b5759d086ccaddad0ac610546c33d118d41b`.
- Tail theorem source SHA-256: `de094c572171a7f59f351bcf136e4070581d88089f75c2155c047b5f9802a7c8`.
- Original exact archived source evidence:
  - Low-deck/final packet SHA-256 `6e8dc22c6a8f18f5c166cd674981fcc7b18e93a444d3a025f824ddddce9e0b74`.
  - Tail packet SHA-256 `6b9b0a9cb863a9d2628f0a236daed0c199d535b941a770ea64b2ad021a096fc5`.
  These private historical packages are not published; all verified Lean
  source files required to replay the result, except the publicly pinned
  upstream dependency, are included here individually.

Axiom output of the independent native import (selected mathematical lines):

```text
'exact_original_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'exact_original_draw18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RunGameZ.SharpOnset.eventualFirstWin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RunGameZ.SharpOnset.sharp_onset_19' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No fresh public-repository clean replay, extra external checker, human
peer review, or Lean 4.38 replay of this exact archive is claimed.
