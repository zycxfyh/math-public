# Exact formal proof and reproducible artifacts

The [immutable native proof](https://github.com/zycxfyh/math-public/tree/02753410a176ba1e175162f8a3c6aa8c4da153a0/lean/p064-exact-cover4) is public at commit 02753410a176ba1e175162f8a3c6aa8c4da153a0, tree bb75ec16c47e698f20cd0dd6f0d93acda5db32fd. Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.

- Source-only archive: d1505425ad59dfb99778e84423fa9f2070bc2112d990baccca083812a9e58254 (31 members, 26 Lean).
- Full verification archive: 1e31725d07ef80d9de1efa24dca802ef92f4172d314326644eb32172203e92e1 (71 members, 27 Lean including one supplementary probe).
- Native source manifest: e7c575e4afb5a787576eaa44dc73e4d8fd796d1c17b4a0687b79a1dfefac93a5.

Both original archives CRC pass; every archived Lean source matches its qualified local file. All 26 committed source blobs at the exact public proof commit have been independently matched byte-for-byte to actual qualified source. The native audit reports 44 statements using only standard axioms or a subset, six semantic controls. The full verification archive and audit are historical qualification evidence; no fresh public replay or alternative external checker was run for this manuscript.

Main native declarations: CubeCover4.original_ec4_exact and CubeCover4.original_needs_four_iff, CubeCover4.cover_semantic_equivalence, CubeCover4.cover4_upper, CubeCover4.cover3_except_missing_singleton, CubeCover4.no_short_real_cover. The proof checks exact intersections of 536 table plane witnesses, 256 disjoint checked intervals and all 65,536 mask targets; 16 are the omitted-singleton family by the exact equivalence. These are source/proof counts, not a new discovery run.

Use the [public replay](https://github.com/zycxfyh/math-public/blob/02753410a176ba1e175162f8a3c6aa8c4da153a0/lean/p064-exact-cover4/README.md) with pinned Lean and Mathlib, and [native verification](https://github.com/zycxfyh/math-public/blob/02753410a176ba1e175162f8a3c6aa8c4da153a0/lean/p064-exact-cover4/VERIFICATION.md) for exact proof evidence. The prior PROOF-MAP.md is retained locally and not copied into the manuscript archive.

## Actual manuscript build

MiKTeX 25.12, pdfTeX 1.40.28, BibTeX 0.99e. Run from this folder:
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    bibtex --disable-installer paper
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex

Alternative Typst engine 0.15.1, Python binding 0.15.2: compile paper.typ to paper-typst.pdf. Actual 4-page AMS and 4-page Typst documents rendered and reviewed. Three typed source records and five citation occurrences in each format verified.
