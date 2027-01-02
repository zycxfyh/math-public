# Proof and rendering record

## Exact proof and evidence

The source-facing terminal is `P032Taylor.original_rational_Koszul_and_no_globalStrict` in the [immutable proof snapshot](https://github.com/zycxfyh/math-public/tree/34d6ac68362a9e358a13d49360c57c69bebd1e14/lean/p032-taylor-obstruction). The [merged proof PR #45](https://github.com/zycxfyh/math-public/pull/45) accepted head `877626577a0ae85583ae8e76e36ce7b69aa15304`, tree `862125f5c22eefb86b576012becff92ab8c90896`, and merge `34d6ac68362a9e358a13d49360c57c69bebd1e14`. The [public native qualification](https://github.com/zycxfyh/math-public/blob/34d6ac68362a9e358a13d49360c57c69bebd1e14/lean/p032-taylor-obstruction/P032-ORIGINAL-SOURCE-PUBLIC-VERIFICATION.json) has exact SHA-256 `505e17397e6966e31a745bfb25267ab81c09a1b4bb2ad4db926ad6cd9ce5f48f`. The native verification comprised 96 accepted axiom reports (one superseded intermediate conjunction is not in the active roster), 95 newly registered declarations, 31 new positive Lean modules and four genuine false controls in two text-only sources. The 11 earlier modules and their nine historical declarations are retained without reclassification.

The exact pins are Lean 4.38.0-rc2 `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`, Mathlib `b7808c32e98265187e4a9da8ff7380cebbf94efc`. [Lean proof replay run 53250049100, plan job 164904992813](https://github.com/zycxfyh/math-public/actions/runs/53250049100/job/164904992813) passed 161 tests, checked the catalogue's 4302 sources, 3146 declarations and 76 groups, and selected only P032. [Replay job 164905121155](https://github.com/zycxfyh/math-public/actions/runs/53250049100/job/164905121155) succeeded: 42 compiled, 0 reused, 104 declaration names/owners/exact standard-axiom sets, 171,233,582 bytes exported and accepted by LeanChecker, 69 seconds after setup. Its build cache was saved. [Proof Atlas run 53250049105](https://github.com/zycxfyh/math-public/actions/runs/53250049105) build job 164904992595 passed. This manuscript preparation did not rerun Lean.

The native theorem establishes the explicit sufficient positive Koszul witness and exclusion of global necessary strict-presentation data for the same rational local quotient. It is not a formalization of every higher A∞ operation or a general model-category comparison. The alternate entry-ideal argument is presented as mathematical exposition, separate from the native projection/terminal route.

## Actual manuscript render

The PDF was built on 2 January 2027 at 12:55 Beijing time using existing pdfTeX 3.141592653-2.6-1.40.26 (TeX Live 2025/dev/Debian). The first attempt found no configured pdflatex format; bundled Tectonic's offline cache lacked its format. A transient format and font map were constructed from existing installed TeX files in an isolated temporary directory; no installation, download, or system-configuration change was needed. The final two actual pdfLaTeX passes both succeeded. The final pass reported no overfull or underfull boxes, LaTeX or package warnings, errors, or unresolved references. Both stdout logs have SHA-256 `a2502a223f67220aa69aed1f9dca870ce01a0e25f50a4402f890d82bdae0d2c7`; final compiler log SHA-256 `4c9305c6508a6b82b80c4c94886ea5c0124738812ed0fa3c9cf4715af2199107`. The timestamp input was SOURCE_DATE_EPOCH=1798865700 (actual render start). To accommodate the installed vector fonts, the frozen mathematical body was preserved and only publication metadata, ordinary line breaks, OT1 font encoding and literal typewriter formatting of the terminal identifier were adapted.

The published file contains 9 A4 pages, 256,583 bytes. All 9 pages were rendered by Poppler at 120 DPI and visually inspected: equations and matrices, titles, references, page numbering and margins were readable with no clipping or overlapping. PDF fonts report 19 embedded, subsetted Type 1 fonts with Unicode maps and no bitmap font. Extracted text contains the exact copyable Lean terminal, proof commit, and public receipt SHA-256; all pages are nonempty, no PENDING/undefined placeholder or replacement glyph. Seven external link annotations reference six distinct original papers, repository and evidence destinations; 31 internal named destinations resolve to valid pages.

- Editable source SHA-256: `c00019e2d9e2027b5210f5f585c1d742a78820c8bef8a57ae8b9086e1110215a`.
- Published/raw PDF SHA-256: `d5b51ec05c203cd5445f11f518fd75f5406ff4eca5a4b616d145eb071da519c7`.

## Rebuild

From this directory with a configured TeX distribution providing the standard article class, amsmath, amssymb, amsthm, hyperref and Computer Modern/AMS/Euler fonts:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

The visual/pagination checks concern the actual published bytes; other TeX versions may produce different serialization timestamps and font object IDs. No proof sources, historical proof receipts, private logs, or external article text are duplicated here.
