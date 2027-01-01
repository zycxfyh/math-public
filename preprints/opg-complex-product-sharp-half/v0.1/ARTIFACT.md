# Technical note proof and rendering record

The [immutable proof snapshot](https://github.com/zycxfyh/math-public/tree/530eb2eb1934fdd310befa8012e3874c7ee8d2b5/lean/opg-complex-product-sharp-half) and [public native receipt](../../../lean/opg-complex-product-sharp-half/NATIVE-PUBLIC-VERIFICATION.json) record ten accepted modules and 47 distinct audited declarations, all using propext, Classical.choice and Quot.sound, with zero sorry. All ten public source hashes matched the recorded hashes, and the explicit audit roster matched the catalogue when preparing the manuscript. Historical Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; no fresh Lean verification performed for this note. The original existence result and earlier observation are credited in the text.

Actual native MiKTeX 25.12 pdfTeX 1.40.28, two successful passes after an initial missing-package failure. Geometry and microtype were not installed; only the preamble's layout changed to explicit native LaTeX lengths, with the entire document body byte-identical to the frozen draft. No package installation. The final compiler log had no LaTeX error, rerun warning or overfull box. All 3 A4 pages were rendered and visually inspected, and seven links checked. The published PDF's normalized serialization differs from the raw native PDF, but its three pages have identical extracted text, rendered pixels, links and document information. Raw native PDF SHA-256: 74250f5f72b622e3986b3329f5621897b574be2371f0176da24b11fa3ae2436f.

## Build

From this directory, with an existing TeX distribution providing the standard LaTeX article class, amsmath, amssymb, fontenc, Latin Modern and hyperref:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

On MiKTeX, the actual invocation also used `--disable-installer`. Compare visual content and links, not byte hashes across different PDF serializations or timestamps. No proof file, old receipt, private evidence, or external article is duplicated here. This folder adds only a manuscript version of the existing family.
