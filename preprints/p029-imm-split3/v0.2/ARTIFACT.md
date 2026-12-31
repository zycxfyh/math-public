# Exact formal artifact — arbitrary-field classification

## Immutable proof and archive

- [Current qualified source tree](https://github.com/zycxfyh/math-public/tree/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3), examined in preparing this document.
- [Batch01 source tree](https://github.com/zycxfyh/math-public/tree/91e00c65d5067c2d214cc8f310c8dca95d81833b/lean/p029-imm-split3) (proof sources, not the new v0.2 manuscript). [Archive manifest](https://github.com/zycxfyh/math-public/blob/91e00c65d5067c2d214cc8f310c8dca95d81833b/ARCHIVE-SHA256SUMS.txt) contains the arbitrary-field sources and the earlier v0.1 binary manuscript. The DOI for that archive is [10.5281/zenodo.25774139](https://doi.org/10.5281/zenodo.25774139).
- Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Original 35 modules and twelve additional arbitrary-field modules; [combined dependency order](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/BUILD_ORDER.txt), SHA-256 `eaad74206ef1654d33c292d3d2f5aead16fd1c5fcfab05be693ba2dcf63f4a04`.
- [Original manifest](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/SHA256SUMS) SHA-256 `fb953820989f9ae05424df2e64dcc8483d8f01bc610060c301231f75513171ef`; [additional manifest](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/FIELD-SHA256SUMS) SHA-256 `b0f6a1cd50a6d4dae0d08ba4f21b895b122f15958e03760b181572879d53328e`. These digest values are from the immutable batch01 manifest; native proof source is not modified by this manuscript.

## Core statements

All names below use namespace `P029`.

| Native declaration | Purpose |
| --- | --- |
| `ArbitraryField.classification` (`FieldCatalog.lean`) | Every finitely generated faithful IMM module over `TrivSqZeroExt K (Fin 3 → K)` is isomorphic to exactly one model; no extra input scalar structure. |
| `ArbitraryField.accepted`, `ArbitraryField.model_unique` (`FieldCatalog.lean`) | Every model is finite, faithful, IMM; different indices cannot be ordinarily R-linearly isomorphic. |
| `ArbitraryField.total` (`FieldCatalog.lean`) | Exact class count for every finite coefficient field. |
| `FieldExtension.twoClassification`, `threeClassification`, `independentOnlyBinary` (`FieldMiddle.lean`) | Exhaustion and exclusion of the independent normal form for any field not having exactly two elements. |
| `FieldExtension.orderedEquiv`, `formEquiv`, `planeEquiv`, `unorderedEquiv`; `geometry`, `geometryBinary` (`FieldGeometry.lean`) | Geometric parameter bijections, with binary coefficient transport in the last theorem. |
| `FieldExtension.tri_iff`, `dep_iff` (`FieldPlanes.lean`); `trace_iff` (`FieldTrace.lean`); `ind_iff` (`FieldUnordered.lean`) | Characterization of fixed-ring isomorphism within each marked family. |
| `FieldAudit.exactly_one`, `all_valid`, `census` (`FieldAudit.lean`) | Independent import using the literal endomorphism range equals ideal multiple of the top submodule; intrinsic cardinality of every complete irredundant valid family. |
| `FieldAudit.two`, `three`, `four` (`FieldAudit.lean`) | Exact values 107, 405, 1451 and rejection of 1479 at field order four. |

- [FieldCatalog.lean](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/FieldCatalog.lean), SHA-256 `3694a1bd6382afbb9fc2e3820346ff4aa035bd405f36c8b4199607507e04d812`.
- [FieldGeometry.lean](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/FieldGeometry.lean), SHA-256 `eb1cd081cff1cdd831458af0e0e9b2afaf6335ebac0633c964d695efc52`.
- [FieldAudit.lean](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/FieldAudit.lean), SHA-256 `53fceff2fe59ea2f65485b3043990d9fa48a96bb5d9a425a205be1f9da0a1f48`.

## Recorded verification and replay

The existing [verification record](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/VERIFICATION.md) states that twelve additional files compiled against the original 35-module base, a separate import checked 43 declaration names, defining modules and exact axiom sets, and LeanChecker accepted the 145,692,095-byte export of these declarations and their dependencies using Lean's kernel. The 43 reports list exactly `propext`, `Classical.choice`, `Quot.sound`; the public [catalogue](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/formalization.yaml) retains the two original targets and all 43 checked additions, with zero sorry. This is the prior recorded proof run, not a new reproof, independent human review, or author endorsement.

The [existing replay instructions](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3/README.md) use the pinned `lean-toolchain` and `lakefile.toml`, source manifests and dependency order. From the exact group directory, the recorded commands are `lake update`, `lake exe cache get`, `bash replay.sh`; replay is not required for a document-only version increment. Use the existing resource and dependency gates before any future re-execution.

## Mathematical boundary and attribution

Original problem: Violeta Leoreanu-Fotea and Erisa Cumpăratu, [Image Multiplication Modules over Commutative Rings](https://arxiv.org/html/2612.40528v1#S9), Problem 9.1, and the prior structural criterion and dimension pairs in Section 6 (Theorem 6.12, Corollary 6.21). The mathematics here exhausts the specified fixed split ring with three-dimensional radical, not all Artinian local square-zero rings. The proof uses ordinary module isomorphisms that fix each element of the given ring; no quotient by arbitrary automorphisms of the radical is taken. The earlier binary-specific [formal artifact](https://github.com/zycxfyh/math-public/blob/91e00c65d5067c2d214cc8f310c8dca95d81833b/preprints/p029-imm-split3/v0.1/ARTIFACT.md) remains unchanged.
