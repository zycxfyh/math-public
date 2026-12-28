# The edge degree-diameter problem for abelian Cayley graphs of degree four and six

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/abe6098c7f05168e292ffcb0cc18461afcf5aa68/lean/erdos934-abelian).
- Manuscript: [PDF](paper.pdf), [Typst](paper.typ), [AMS LaTeX](paper.tex), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{abelianCayleyEdgeDiameter2026v01,
  title = {The edge degree-diameter problem for abelian Cayley graphs of degree four and six},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/erdos934-abelian/v0.1},
  note = {Technical preprint, version 0.1, 28 December 2026}
}
```

## Document reproduction

The four-page PDF was rendered from the matching Typst source using
Python 3.15.3, Typst binding 0.15.2 and engine 0.15.1:

```sh
python -c "import typst; typst.compile('paper.typ',output='paper.pdf')"
```

The historical checks recorded a successful render and visual review.
The AMS LaTeX mirror was checked with Pandoc 3.15 (`-f latex -t plain`);
pdfLaTeX was not executed.

Exact SHA-256 digests:

- `paper.typ`: `309c9b8920f6a15d9d8d4899bd8cca9babf2f2c8ac22da55e93204b1df31be96`
- `paper.tex`: `0ce5edc41e58cfcecc240a0870809be20e1542a892f85ef87cc757a799d75791`
- `references.bib`: `3374097ebf85303361423b5de17d881643f98873f9b20e2ccb33a0d7960e358b`
- `paper.pdf`: `0d1345d90cae1a6c00f7990294bfc1a41a8929b601fd6e8db67901f041a9c8a5`
