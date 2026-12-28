# The sharp eventual winning threshold for the finite normal (6,5) sequence game

Version 0.2, 28 December 2026. Technical preprint.

- Artifact maintainer: GitHub account `zycxfyh` (repository maintenance; not an attribution of human authorship).
- [Exact native proof](https://github.com/zycxfyh/math-public/blob/debcb79a59043dc7ec5caadaf1313c7913db1cb8/lean/hughes-normal65-onset/RunGameZ/SharpOnsetFinal.lean)
- Manuscript: [PDF](paper.pdf); [Typst](paper.typ); [AMS LaTeX](paper.tex); [references](references.bib); [formal artifact](ARTIFACT.md).

Version citation:

```bibtex
@misc{hughesnormal65onset2026v02,
  title = {The sharp eventual winning threshold for the finite normal (6,5) sequence game},
  year = {2026},
  month = {dec},
  howpublished = {https://github.com/zycxfyh/math-public/tree/main/preprints/hughes-normal65-onset/v0.2},
  note = {Technical preprint, version 0.2, 28 December 2026}
}
```

## Reproduction

The released 5-page PDF was rendered from the matching Typst source
with Typst Python binding 0.15.2 (engine 0.15.1) on Python 3.15.3;
the recorded local generation took 0.167 s:

```sh
python -c "import typst; typst.compile('paper.typ', output='paper.pdf')"
```

The LaTeX mirror was checked with Pandoc 3.15 (`-f latex -t plain`);
pdfLaTeX rendering was not performed. The artifact is a technical
preprint, not a journal publication.

Exact SHA-256 source and output digests:

- `paper.typ`: `e8b433872f6526c59542b8f6eead27b0944b4f202372266df0f0845c03cb46b3`
- `paper.tex`: `fdebdfa125c7182b918340d51261ae15b9d9e7865d3122ad1ac98a6652073ef8`
- `references.bib`: `404608a58583d849b13449402abbe043cd402416c84b6ec4fe6e2819bde55d3c`
- `paper.pdf`: `7adc4ee3ab1dce8222fa3ab46140044cca8aa8ee063453e207f1c6283104b7be`
