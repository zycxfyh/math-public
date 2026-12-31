# Faithful image multiplication modules over a split square-zero ring with three-dimensional radical

Version 0.2, 31 December 2026. Technical preprint, rendered and verified.

- Author metadata: Zihan Xi, ORCID [0009-0003-3563-9867](https://orcid.org/0009-0003-3563-9867). ChatGPT contributed to development, verification and preparation, as recorded in the [collection README](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/README.md) and [citation record](https://github.com/zycxfyh/math-public/blob/97e1022fe445bec2b7265f3277111080c895db86/CITATION.cff).
- This extends and supersedes for mathematical scope, but does not replace, the [binary version 0.1](https://github.com/zycxfyh/math-public/tree/91e00c65d5067c2d214cc8f310c8dca95d81833b/preprints/p029-imm-split3/v0.1) (28 December 2026). Its PDF, source and evidence remain immutable.
- Exact [native proof tree](https://github.com/zycxfyh/math-public/tree/97e1022fe445bec2b7265f3277111080c895db86/lean/p029-imm-split3), also represented in the [batch01 proof archive](https://github.com/zycxfyh/math-public/tree/91e00c65d5067c2d214cc8f310c8dca95d81833b/lean/p029-imm-split3).
- Editable source files: `paper.tex` (AMS LaTeX, continuing the v0.1 document class and packages) and `references.bib`. The new mathematical edition has no Typst rendering or alternate source yet; the old binary Typst source is not a source of this edition.
- `ARTIFACT.md` records exact native declarations and older verification. No Lean run is needed for this manuscript-only increment.

## Scope

Complete classification in the specified fixed split ring `k ⋉ k³`, over an arbitrary field, with ordinary R-linear isomorphisms preserving radical labels. Finite-field count `2 + (q²+q+1)(q³+q+1) + 28·1_{q=2}`. The independent rectangular family exists only in the two-element field.

The larger-dimensional and nonsplit cases of Problem 9.1 remain outside the result. The original paper and prior dimension pairs are credited.

## Citation and release boundary

Cite this version-specific repository path at the immutable commit containing the manuscript. The rendered PDF and editable sources are preserved byte-for-byte from the qualified release candidate. The already issued DOI `10.5281/zenodo.25774139` identifies the earlier batch01 archived proof collection, **not this new PDF**. No submission to arXiv or Hexagon is being represented.

Version citation (set `url` to the immutable repository commit containing this version):

~~~bibtex
@misc{splitIMMXi2026v02,
  author = {Xi, Zihan},
  title = {Faithful image multiplication modules over a split square-zero ring with three-dimensional radical},
  year = {2026},
  month = {dec},
  note = {Technical preprint, version 0.2; Lean proof artifact separately archived},
}
~~~

## Exact qualified source and rendering digests

- `paper.tex`: 25613 UTF-8 bytes, SHA-256 `00a8efd3997ecafd0d7d9038f96ee749a5a3d7f7219207e48e65806715d5152e`.
- `references.bib`: 1337 UTF-8 bytes, SHA-256 `0a06cc1dff3c18543aaed9003e3e3e375faef1fa2f9a50f70ada3448c5ccf1dc`.
- `paper.pdf`: 297210 bytes, SHA-256 `e944e078c5a674fa2c5ab2dd06fa9701ab809e544a957e66b8f74d7cadd77197`, 10 letter-size pages.
- Rendered using pdfTeX 1.40.26 (TeX Live 2025/dev/Debian), BibTeX 0.99d, with existing AMS packages. Three pdfLaTeX passes and BibTeX exited successfully. Final LaTeX and BibTeX logs contain no warnings. The initial rendering diagnostic and formatting-only source diff are retained.
- PDF author/title metadata is present; all 10 pages were rendered and inspected. Five unique external URI targets (ORCID, exact proof tree, old binary edition, original arXiv paper and archive DOI) are encoded as actual PDF link annotations; this is not a fresh live test of external destinations. The private qualification record was sealed with SHA-256 `b69332a46b4e1c0c8716af6bcb91496dfcdddc41d342fc3780b87de64205fbd7`; page images and raw logs are not redistributed.

## Document reproduction

Using an already qualified AMS LaTeX installation, render the staged source in an isolated directory (no installer/shell escape):

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape paper.tex
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape paper.tex
~~~

This run required job-local configuration of the already-installed TeX Live files because the cloud package tree lacked its generated system ls-R, format and combined font map. No package installation, global configuration mutation or shell escape was used. Exact commands and original font-map fragment digests remain in the sealed local render receipt. Follow the same qualification checks in any new environment.
