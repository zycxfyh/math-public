# Exact formal proof artifacts

| Instance | Frozen public source | Closure |
|---|---|---|
| Five symbols | [source](https://github.com/zycxfyh/math-public/tree/4b8c4d25f41b74a3bc9ee7fc47c2f43632e25d97/lean/p073-ulam-n5) | 77 checked modules |
| Six symbols | [source](https://github.com/zycxfyh/math-public/tree/c8b64c47a45deb6a8e471511baff8694896ae1d9/lean/p073-ulam-n5/n6) | 105 checked modules, 103 new and 2 shared |

The first public manuscript is [v0.1](https://github.com/zycxfyh/math-public/tree/fe4855f8284a0932ea86f1ee90dd3b77abdc6ed6/preprints/p073-ulam-n5/v0.1), preserved. The original question is Sun–Zhao–Ge, [arXiv:2612.40620v1](https://arxiv.org/html/2612.40620v1), Section 6; their Example 2 supplies the five-symbol size-18 witness.

## Replay

Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Native qualified source closure digests:
- n5 base source-only archive: 23dfc0f5b61f81e4c9c5a974271e96338046dcc4a69ae8b4a27da0b03944e8c4
- n5 base full archive: cf211c51ade4971adc4bbb42d7bd8a1f249bc70b683652c4e79a93974b01e3e4
- n5 catalogue source-only archive: 24f91bf5e71cea2771c63b1d77df2246f6e7907c221d569e09b8a86bb255a967
- n5 catalogue qualification archive: 2ff428b9e2d6241150743a9a555a5d979a8684d9f7cbc3e901e0888a82c9b1f2
- n6 source-only archive: e8f140bfa3baed8cf1265f2fda1ee64c92b89e1b62794318c9d8228cc9d8c117
- n6 full qualification archive: ee2c36b16f119d4d94d983c3577e349520871a74ed33e7b5af386aa9a6f647a8
- n6 actual final receipt: 5ec6d3af5a72b2efc3c7b145102b6ca997caac7927047cc8c0b7d3ac4a9aecc8
- n6 projected 106-entry build closure manifest: 58f75e21f8a3f11e00f4a5ab2ec6696f3854ecaad401e914198d5eebd8926d9b

See native [n6 verification](https://github.com/zycxfyh/math-public/blob/c8b64c47a45deb6a8e471511baff8694896ae1d9/lean/p073-ulam-n5/n6/VERIFICATION.md) and [replay](https://github.com/zycxfyh/math-public/blob/c8b64c47a45deb6a8e471511baff8694896ae1d9/lean/p073-ulam-n5/n6/README.md). From the shared parent project on a POSIX Bash host (pinned commit above):
```sh
cd lean/p073-ulam-n5
lake update
lake exe cache get
bash n6/replay.sh
```
The public projection was checked byte-for-byte against both original archives including the two original common modules, with all 106 SHA entries passing. Historical native acceptance and independent import audits cover all 105 n6 modules. 13 audit entries report only the standard axioms or a subset; four negative controls reject malformed certificates. Fresh public-checkout replay and alternative external checker for n6 have not been performed.

Principal declarations in each of the namespaces `UlamFive` and `UlamSix`: `original_nonlifted_upper`, `original_nonlifted_maximum`, `original_catalogue_complete`, `native_row_valid`, `original_four_exact_orbits`, `original_global_extremizer_count`. The exact individual orbit counts are `UlamFive.original_all_orbit_sizes`, `UlamSix.original_orbit_sizes`, and `UlamSix.original_every_orbit_card`. All statements concern excluded lifted balls, not unrestricted anticodes.

## Manuscript build

Document build tools: MiKTeX 25.12, pdfTeX 1.40.28, BibTeX 0.99e; type:
```sh
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
bibtex --disable-installer paper
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
```
Alternative: Typst 0.15.1 via Python binding 0.15.2, compile paper.typ to paper-typst.pdf. Native source manifest and citations validated by existing research helpers.
