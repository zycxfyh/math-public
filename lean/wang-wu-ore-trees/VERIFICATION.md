# Native and independent qualification

- Lean 4.37.0-rc1; exact Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Pinned original upstream OreOddTrees: `f22bd4e2e50ad8d8960b8489687caab82c13e7f5`.
- Six original Lean source modules, exact Lake config/manifest,
  attribution and optional independent audit driver.
- Native archived export SHA-256: `8ea2809986b423762e54d00b981825efb4786c54f825b53455821a5900c9afac`,
  63199747 bytes.
- Nanoda: 11870 declarations accepted
  (exit 0); con-ron: 10996 accepted
  (exit 0). Different checker counts are not separate mathematical theorems.
- Two negative controls rejected (forbidden Classical.choice
  dependency and a mismatched selected theorem type).
- Exact historical archive SHA-256: `868bdee3c64c05e4a836a8d0eca29f49adc61e5c1e78064c84cd582c4121fe89`,
  receipt SHA-256: `652911d839e6090110d607148580e962da974a1eb841d6671b8ed021c996ef7d`.
- Source manifest SHA-256: `a7ebbb5a0e724967796cfdeccc4a5d74ae159ab8998c18ea0c9b8a6a6a3f0b85`.

The selected qualified declarations are:

- `LocalTransfer.prescribed`
- `LocalTransfer.extend_two`
- `LocalTransfer.transfer`
- `LocalTransfer.Move.gain`
- `LocalTransfer.move_exists`
- `LocalTransfer.Route.bound`
- `LocalTransfer.bounded_completion`
- `LocalTransfer.Route.charged_work`

The verified axiom set is propext, Classical.choice, Quot.sound.
The conditional charged-work bound is not a proof of the local
constructor implementation or its per-round runtime. Fresh public
checkout replay has not yet been run.
