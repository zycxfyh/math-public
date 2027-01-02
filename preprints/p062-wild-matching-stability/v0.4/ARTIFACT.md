# Manuscript proof artifacts

Version 0.4, 2 January 2027.

All historical results and evidence in [v0.3](../v0.3/ARTIFACT.md) remain unchanged. Historical owner tree 69ed393b2016f2d3e22696ea99811ee0316b1d6c; new owner tree a6c166770dee6cf9786915cdb111a665f060412f. [Accepted merge 63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9](https://github.com/zycxfyh/math-public/commit/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9), [PR 80](https://github.com/zycxfyh/math-public/pull/80).

- [Exact new proof](https://github.com/zycxfyh/math-public/tree/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438).
- [Polynomial ordinary recurrence](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/P062FeedbackRamsey.lean), [pointwise theorem and finite defect](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/P062FeedbackAnalysis.lean), [tripartite witness](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/P062FeedbackTripartite.lean), [controls](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/P062FeedbackControls.lean).
- [Native source-bound receipt](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/P062-INDEPENDENT-FEEDBACK-PUBLIC-VERIFICATION.json), [axiom audit](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/AXIOM-AUDIT.json), [source checksums](https://github.com/zycxfyh/math-public/blob/63a7f7f6e2fe233bd13643ca59fa9fa2e33d2ef9/lean/p062-independent-feedback-438/SHA256SUMS).
- Lean 4.38.0-rc2 f0762daa887268d43a6198ba4c4eed7f8e3ad59b, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Eight new mathematics modules and 16 necessary 4.38 ABI dependency source snapshots; 76 audited declarations (47 theorems, 29 definitions), zero sorry. A legitimate native false control was rejected with exit 1 and no object. 17 direct Prop bindings. Native qualification SHA-256 c5e6dff6fb3ab7a34a9fe2f562f90a04582b09a33d0ad87ca1e8dcd31461e941.
- [Official plan SUCCESS](https://github.com/zycxfyh/math-public/actions/runs/53308514331/job/165090150611), [new 24-module public replay SUCCESS](https://github.com/zycxfyh/math-public/actions/runs/53308514331/job/165090379186), [Atlas build SUCCESS](https://github.com/zycxfyh/math-public/actions/runs/53308514308/job/165090150934). All 24 necessary new-ABI modules compiled, no old objects reused, 76 declaration/module/axiom audits and 94,625,863-byte kernel export accepted. Old P062 root was not selected for replay. Scope is the independent-feedback class, not the full original Conjecture 2.2.

Document reproduction:

    pdflatex --disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
    bibtex paper
    pdflatex --disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
    pdflatex --disable-installer -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex

Only manuscript/navigation is changed in this edition; no Lean rerun is needed for document-only changes.
