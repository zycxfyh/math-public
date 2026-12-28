# Extremal non-lifted Ulam anticodes on five symbols

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/4b8c4d25f41b74a3bc9ee7fc47c2f43632e25d97/lean/p073-ulam-n5).
- Manuscript: [PDF](paper.pdf), [Typst](paper.typ), [AMS LaTeX](paper.tex), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{ulamFiveExtremizers2026v01,
  title = {Extremal non-lifted Ulam anticodes on five symbols},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/p073-ulam-n5/v0.1},
  note = {Technical preprint, version 0.1, 28 December 2026}
}
```

## Document reproduction

The three-page PDF was rendered from the matching Typst source using
Python 3.15.3, Typst binding 0.15.2 and engine 0.15.1:

```sh
python -c "import typst; typst.compile('paper.typ',output='paper.pdf')"
```

The final corrected source rendered successfully in 0.166 s; all three pages were visually reviewed.
The AMS LaTeX mirror was checked with Pandoc 3.15 (`-f latex -t plain`);
pdfLaTeX was not executed.

Exact SHA-256 digests:

- `paper.typ`: `5013a684178fa2475dd5208374eb9b912141dc9e9eda0f488881a6b1fdaffcd6`
- `paper.tex`: `19fb5bf62ab996f9665037f5fbc743f0d9fb28b113cfcd2c3d1523d9269b24b0`
- `references.bib`: `a18c1d8fc2fdd85347a260603c1193348bf7c3aacc1b250d748ec226167eae2f`
- `paper.pdf`: `9025a070ea12b06d1f04847eafc84fd07b5c48e90cba1dd1b605cc600eb9007f`
