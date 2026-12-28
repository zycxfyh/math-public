# Exact formal proof artifacts

Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Native source order and reproducer are included in the public proof project. The original [finite table](https://github.com/zycxfyh/math-public/tree/1026e1340505e3f4b177a9192b5074f1dcea322f/lean/p020-matchcount) and the [rank-two announcement-one theorem](https://github.com/zycxfyh/math-public/tree/ce6d8ceb73654cf2b4813beb6d21d787e0b9a441/lean/p020-matchcount) precede the announcement-zero native increment.

## Exact verification evidence

- Base 54-module source-only archive SHA-256: 27344cc82a5fc113537109956f0e564748891495fc780d5bb0768b37b44ad8e4. Base reports 37+6 standard-only audits.
- Announcement-one six-module source-only archive: c616b78e60227a5009e412067641e485c0c84954f9f2be530e90d1a7ecd31d2e, full qualification 86fad4f0279b397ac7442c5aa7febdb0126134399029a741b34dc093c050f007, final receipt 4060401a8fd7afe4a7c51a1e49359fa1ef9e75c27eaaa4bbca93ae8493eb0c04. Accepted-source manifest 07668781502fe5968ac2161ee85e82cc276f8c1ad6c70a18dd9925798a914a7f; ten standard-only reports.
- Announcement-zero four-module source-only archive: 1ec71b3d12f7d304ec832a7d4cb95e75beea38954e3e2a460e2af348c875e4b9, full qualification 0d3bdd5ac7435cc9e5ca3deb3d9d75c25b7493f6bb131f8d898e52f9ba94f4c9, final receipt 23a4502d87bf5805cd242aef392be032af04145981d10169afde05d540de6ccc, final source manifest 3ac64f7344e3803570c9aba2740d69cb5c9d86968d736ac98705da4532f24786, audit log 497ca4649bba8a870307556cd990f02ff240c37615fc501b75d0a3c41360828d. The twelve native axiom reports include actual legal-path lower and ordered baseline lower, and the native parametric upper reduction. Both original increment ZIP CRCs and every archived Lean file matched the qualified local file. The fixed-rank numerical asymptotic corollary uses elementary tournament reasoning and is not a separate Lean result.

The four actual new modules are MatchAnnZeroOrder, MatchAnnZeroLower, MatchAnnZeroUpper and AuditMatchAnnZero, and reuse the prior 60 source modules. The full joint [64-source proof](https://github.com/zycxfyh/math-public/tree/65cafca0961157ef7e52bb89566360202e3f150c/lean/p020-matchcount/) is frozen at public commit 65cafca0961157ef7e52bb89566360202e3f150c. All 64 committed Lean source blobs were matched byte-for-byte against the actual qualified local files. Public combined manifest SHA-256 81bffdb3eb447a395d3f3b26ea5960723c036463c8d01ebe5e47500a7765d2fb and [native verification receipt](https://github.com/zycxfyh/math-public/blob/65cafca0961157ef7e52bb89566360202e3f150c/lean/p020-matchcount/VERIFICATION.md) SHA-256 85576e4cac2736c6e9b51c77c5e0a4e1ed132cb1ba3a3f37223782bd697a1392. Follow the [public replay](https://github.com/zycxfyh/math-public/blob/65cafca0961157ef7e52bb89566360202e3f150c/lean/p020-matchcount/README.md) using lake update, lake exe cache get, bash replay.sh. No additional Lean compilation was performed for the manuscript. No separate external checker or fresh public-checkout replay is claimed.

Principal declarations: MatchingCount.exact_certified, MatchingCount.exact_path_model; MatchingCount.RankTwo.baseline_path_lower, MatchingCount.RankTwo.arbitrary_rank2_ann1_actual and MatchingCount.RankTwo.ordered_top2_exact; MatchingCount.RankTwo.AnnZero.feasible_path_lower, MatchingCount.RankTwo.AnnZero.ordered_baseline_lower, MatchingCount.RankTwo.AnnZero.upper_reduction.

## Reproducible manuscript

MiKTeX 25.12, pdfTeX 1.40.28, BibTeX 0.99e. From this folder:
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    bibtex --disable-installer paper
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex

Alternative actual Typst 0.15.1, Python binding 0.15.2, compiling paper.typ to paper-typst.pdf. Existing typed source validation, reference check and citation AST comparison all passed. The only source is Qin–Sun, arXiv:2612.41261v1, §7.1, Conjecture 7.3, Prop. 7.4.
