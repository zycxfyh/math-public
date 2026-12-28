# Localization fails for finitely generated image multiplication modules

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/dc43c13368a03eb52229581468c968a478a38bfd/lean/p028-imm-localization).
- Manuscript: [PDF](paper.pdf), [AMS LaTeX source](paper.tex), [alternate editable Typst](paper.typ), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{immLocalization2026v01,
  title = {Localization fails for finitely generated image multiplication modules},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/p028-imm-localization/v0.1},
  note = {Technical preprint, version 0.1, 28 December 2026}
}
```

## Document reproduction

The five-page published PDF is the native AMS LaTeX rendering
from paper.tex and references.bib, using MiKTeX 25.12
(pdfTeX 1.40.28). The actual build comprised three successful
pdfLaTeX passes and successful BibTeX, with no unresolved
citations or references in the final log. With the required
LaTeX packages installed, reproduce the sequence as:

```sh
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
bibtex --disable-installer paper
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
```

All five pages were rendered and visually reviewed. The
alternate editable Typst text is mathematically corresponding,
not the source of this published PDF. Its separate three-page
rendering is not the PDF distributed here.

Exact SHA-256 digests:

- `paper.pdf`: `d276a3246b63c3c58a5a5bf1f06991e3ad456fbfc56784ac7db00bf01629ab2a`
- `paper.tex`: `56b28e0acefb4dc32e6001e6fddceead1ce63167f60ea9aefb59b564cafbc1db`
- `paper.typ`: `7388447290b86ef966050fb8b66f83864f504eea82d6b81bac3078fc5cfc29ba`
- `references.bib`: `9d1535b5c403c59875b93ea2ecb9c2d116cb1ba3b32c36b1fce1196c2d78508e`
