# Zelinsky's conjecture with nine distinct prime factors: a three-pair reduction

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/844d3478fb1801fdabdb4f82c583775e5465fbd3/lean/zelinsky-nine-prime).
- Manuscript: [PDF](paper.pdf), [Typst](paper.typ), [AMS LaTeX](paper.tex), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{zelinskyNinePrime2026v01,
  title = {Zelinsky's conjecture with nine distinct prime factors: a three-pair reduction},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/zelinsky-nine-prime/v0.1},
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

- `paper.typ`: `3ff73699386093d5eb85c573eecc914426b078fb0d0e1039a3dc4fb636b9ac63`
- `paper.tex`: `8496fbbca9ba41af3fd9d335c7ac29f1550a074f87709ccbac8ee010c0fe2630`
- `references.bib`: `2ea13a08682877a8c60cd48d740a8beac94ef0369a5ce082e199fce288b1a5c5`
- `paper.pdf`: `7520b1597b50d36989403cdfe78074622c4f6df8b33775151a1e214e05b9078d`
