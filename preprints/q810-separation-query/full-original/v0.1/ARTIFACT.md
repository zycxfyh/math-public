# Proof and rendering record

The [source-facing terminal](https://github.com/zycxfyh/math-public/blob/2b24d8f3286e3196605d037811de827fa369fed6/lean/q810-separation-query/Q810CounterexampleTerminal.lean) proves `Q810.Counterexample.strict_counterexample` and `Q810.Counterexample.original_conjecture_one_false`, refuting Harviainen, Parviainen and Sharma's undirected Conjecture 1. The paper gives an explicit finite construction, not a minimal-order witness. The terminal statement is existential and does not assert the precise numerical order in the exposition. It entails a possible miss of the exact nearest distance by a one-edge scan, not failure of a learning algorithm, necessary change in integer tolerance, a connected witness, a characterization of the nearest graphs, or the DAG conjecture.

The proof was merged in [PR 74](https://github.com/zycxfyh/math-public/pull/74). The [public proof evidence](https://github.com/zycxfyh/math-public/tree/2b24d8f3286e3196605d037811de827fa369fed6/lean/q810-separation-query/append-only-original-counterexample) retains the source-bound ordinary projection, native receipt, separate kernel-internal audit and generated-instance projection. SHA-256 values:
- `Q810-ORIGINAL-COUNTEREXAMPLE-PUBLIC-VERIFICATION.json`: `e019fafb75c2173388b925adb4ff9c7ec4ad523afb2df391e6b4d77b04feb89f`.
- `NATIVE-PROOF-RECEIPT.json`: `b0aa9aa91d0b7a68335fb86f098dbdab711363ae58c9d19543d8291421f220e8`.
- `KERNEL-INTERNAL-AUDIT.json`: `19c8d3d16fcf95b96b0cfcd876e2d2e716e0f455033a9850683b7e1d327bdf6f`.
- `ATLAS-GENERATED-INSTANCES.json`: `add24073099b9a6594de2efa38d8aabfe499ddc441e015784a4815c6fda96aef`.

Native verification: 39 accepted new source/object modules, 473 distinct audited declarations including 16 native kernel-internal names; only standard Lean axioms or subsets, no sorryAx, three rejected literal-false controls. Official Linux cold replay compiled 63 modules and directly checked the 457 fresh ordinary declarations. Final official Linux replay reused 63 modules with no compilation and checked the same 457 ordinary declarations; 255 historical declarations remained unchanged and were not re-audited. Both accepted the 64,634,863-byte export with the kernel checker. [PROVENANCE.json](PROVENANCE.json) records exact merged tree and pins, evidence boundaries and reviewed/current-view historical log hashes without redistributing private logs. The reviewed historical Stage 1–6 digest is not reproduced by the current viewer and has not been replaced. No independent third-party replay or journal peer review is claimed. The manuscript release runs no Lean proof replay.

## Render

PDF produced using MiKTeX-pdfTeX 4.23 (MiKTeX 25.12), amsart class and native LaTeX tools. Eleven US Letter pages; all rendered to PNG at 105 DPI and individually visually reviewed. Final pages 1–8 were byte-identical to their reviewed predecessors, and pages 9–11 were re-rendered and independently examined after code-label wrapping. No overfull boxes, clipping, overlaps or unresolved references. One harmless underfull vertical box on page 7. All 15 distinct external hyperlink targets were checked in PDF annotations. References are self-contained in the LaTeX body; the bibliography is supplied as a companion index. The document uses the repository's existing amsart style with embedded Latin Modern fonts.

Rebuild (configured TeX distribution with amsart, amsmath, amssymb, amsthm, booktabs, array, longtable, lmodern and hyperref):

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

Other TeX builds may have different serialization metadata. See [render-quality record](RENDER-QUALITY.json) and [checksums](SHA256SUMS).
