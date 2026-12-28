# Faithful trace, normalization, and trace colength in dimension one

Version 0.1, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/tree/9ab58d154b370e7cc44bae7cec939bd44c7a7c08/lean/p031-faithful-trace).
- Manuscript: [PDF](paper.pdf), [Typst](paper.typ), [AMS LaTeX](paper.tex), [references](references.bib), [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{weaverFaithfulTrace2026v01,
  title = {Faithful trace, normalization, and trace colength in dimension one},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/p031-faithful-trace/v0.1},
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

- `paper.typ`: `a5ff0080047e12fd05376e008d57b075e5eb933cd46903fac1fc185fca30db71`
- `paper.tex`: `f90b488334ad0b50658c50632878e0a3bb168aade76809c481836ea0e2b6a2a9`
- `references.bib`: `ac3dcf7e5f8a18ef93446dbedefe393cd5db6f09bc3f38677a3260234d359276`
- `paper.pdf`: `d8df482a343131a2c2bb28fa082d85cd6896201c67fcbe8752e56f60cd4f9ef7`
