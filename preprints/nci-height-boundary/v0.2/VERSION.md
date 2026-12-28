# The height-four boundary for non-cancelling intersections

Version 0.2, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/blob/debcb79a59043dc7ec5caadaf1313c7913db1cb8/lean/nci-height4/Height4SharpDraft.lean)
- Positive-side proof: https://github.com/zycxfyh/math-public/blob/3304957bd323a91fb4012f0e281d0a7072513d7e/lean/nci-height3/Height3RawSubfamilies.lean
- Manuscript: [PDF](paper.pdf); [Typst](paper.typ); [AMS LaTeX](paper.tex); [references](references.bib); [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{nciheightboundary2026v02,
  title = {The height-four boundary for non-cancelling intersections},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/nci-height-boundary/v0.2},
  note = {Technical preprint, version 0.2, 28 December 2026}
}
```

## Reproduction

The released 7-page PDF was rendered from the matching Typst source
with Typst Python binding 0.15.2 (engine 0.15.1) on Python 3.15.3;
the recorded local generation took 0.126 s:

```sh
python -c "import typst; typst.compile('paper.typ', output='paper.pdf')"
```

The LaTeX mirror was checked with Pandoc 3.15 (`-f latex -t plain`);
pdfLaTeX rendering was not performed. The artifact is a technical
preprint, not a journal publication.

Exact SHA-256 source and output digests:

- `paper.typ`: `89f1e043a3bc62485817fd15ffbf9499a97cfc860073ef0e85972bbd0bb12868`
- `paper.tex`: `1e55e316e1a1078e2843f7b4d2336b867bd74e5651d0f51ae167cfe4eb1b89e8`
- `references.bib`: `41c1c8f9f32ed407227c9acc6e6845873294992af5718b8150cb831781152d97`
- `paper.pdf`: `3d96deaa3a17ec6202bed1aed70526df901e04ff861b7193096c9f6dbf78cd78`
