# The 107 isomorphism classes of faithful IMM modules over a binary split square-zero ring

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/81b7db2e2c8aa320bd1954f3d487b3fccbf98d7e/lean/p029-imm-split3).
- Manuscript: [PDF](paper.pdf), [AMS LaTeX source](paper.tex), [alternate editable Typst source](paper.typ), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{binarySplitIMM1072026v01,
  title = {The 107 isomorphism classes of faithful IMM modules over a binary split square-zero ring},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/p029-imm-split3/v0.1},
  note = {Technical preprint, version 0.1, 28 December 2026}
}
```

## Document reproduction

The six-page published PDF is the qualified AMS LaTeX rendering from
`paper.tex` and `references.bib`, using MiKTeX-pdfTeX 4.23
(pdfTeX 1.40.28) and MiKTeX-BibTeX 4.2 (BibTeX 0.99e).
With the necessary LaTeX packages installed, the recorded build was:

```sh
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error --job-name=paper-pdflatex paper.tex
bibtex --disable-installer paper-pdflatex
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error --job-name=paper-pdflatex paper.tex
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error --job-name=paper-pdflatex paper.tex
```

All final passes exited successfully; the six pages were rendered and
visually reviewed, with no unresolved references or unknown citations.
The generated `paper-pdflatex.pdf` is distributed byte-for-byte as
`paper.pdf`. The matching mathematical Typst text is provided as an
alternate editable source, not as the rendering source of this PDF.
The prior four-page Typst layout is not this published PDF.

Exact SHA-256 digests:

- `paper.pdf`: `59e9310d72727c9e0092f9ce36d1e6919467f97658555d9bd9ea1afcdcb4b542`
- `paper.tex`: `2678cc9290b6e3f22683c5c5f8e3ad7bc93e48f05ac50804987651bbfb89c5b8`
- `paper.typ`: `119c26a5af160d57a4178ef1c2fd5cfcd431d83fab3ce668d933dd8e51a8fe05`
- `references.bib`: `0959887df3a53b06ed057da41dda2a1e8c250ed4e5f9d64f74720e614871fa66`
