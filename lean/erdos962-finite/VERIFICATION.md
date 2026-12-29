# Native verification

- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
- Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
- 29 groups, 226 checked certificate proofs, six projection summaries, and terminal Result / Original962. Five applicable negative controls and nine final standard-only axiom reports. A prior monolithic approach was killed; the successful proof composes the retained summaries.
- Verified full archive: `e8c4ceee807a66d87fb2b6b81ca07a3d2e43adbb6de0e84d9c728f5327288ffc`.
- Historical qualification receipt: `803a922372856382c53c731e741e8258d9914d91e41aa4cab89d1a7da64bd4f1`.
- Source manifest SHA-256: `a9965b6ac873dd913f7579d9a4d390304e9e39fa447c17e3c3deb42d083bfe42`.

## Result-final

Recorded native audit SHA-256: `1f89a2350b23b60f848498e53652997376600f0a272729c02e13a10119d587ab`.

```text
'Erdos962Finite.Data.finiteGreatest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Data.exactUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Data.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Data.finiteCountsExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Data.exactHistogram' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Original962-final

Recorded native audit SHA-256: `8b314941a6e1b06eb23fe8c287d0ec51950785dddfecac84442f2f3f4771cca9`.

```text
'Erdos962Finite.Original.original_k_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Original.original_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Original.original_no_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos962Finite.Original.original_histogram' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Interval extension

Nine new modules were accepted with the same Lean and Mathlib pins.
The independent consumer restates the bounded maximum with the original
interval and divisor predicate. It proves agreement for arbitrary inputs,
checks both endpoints and their neighbors, and verifies the jump.
The four new mathematical statements and three consumer declarations
reported only propext, Classical.choice and Quot.sound. In a separate
negative control Lean refused the candidate value 209 at 11,687,025
after rewriting the equality to 238 = 209.

The original manifest above covers the first 40 sources. The
[extension manifest](PLATEAU-SHA256SUMS) covers the additional sources
and the combined build order. The GitHub workflow checks the four new
theorems together with the four original results and replays their
dependency closure with LeanChecker, using Lean's kernel.
