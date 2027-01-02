# Proof and rendering record

## Exact proof and evidence

The source-facing terminal is `Q810.original_closest_on_recursive_family` in the [immutable proof snapshot](https://github.com/zycxfyh/math-public/tree/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query). The [merged proof PR #56](https://github.com/zycxfyh/math-public/pull/56) and [native qualification](https://github.com/zycxfyh/math-public/blob/f2611e11d7e3df3cbb8a40c105eb77f164774076/lean/q810-separation-query/NATIVE-PUBLIC-VERIFICATION.json) (SHA-256 `d0aab425e6b073a1fd4536991d4ed6e8fcacf8dbfe512a66a13a1620ae7a46d1`) record the actual Stage 1–6 scope. Lean 4.38.0-rc2 `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`, Mathlib `b7808c32e98265187e4a9da8ff7380cebbf94efc`. The [official Linux replay](https://github.com/zycxfyh/math-public/actions/runs/53266633319/job/164957645325) succeeded with 23 compiled project modules, zero project object reuse, and 168 checked names, defining modules and axiom sets; LeanChecker accepted the exported declarations and dependencies. No Lean runs were performed to register this manuscript.

The native theorem applies to supplied finite-depth recursive join/union decomposition certificates with subsingleton leaves and at least two labels. Comparison is against all distinct labelled graphs; the chosen nearest neighbour changes exactly one unordered edge. The paper's classical recursive-cograph description is mathematical exposition based on prior graph theory, not an additional native P4-free equivalence theorem. The unrestricted Conjecture 1 and distinct directed Conjecture 2 remain outside this manuscript. The original chain theorem, classical decomposition, and prior October 2026 report are credited; no first-priority or independent reproduction of its reported searches is claimed.

## Sealed manuscript render

The accepted version was rendered with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian) and BibTeX 0.99d, with three successful final passes. Six US Letter pages, 16 embedded Type 1 fonts with Unicode maps, three citations, zero unresolved references or overfull boxes; one minor underfull abstract box (badness 1210) was visually inspected and readable. All six final pages were rendered at 110 DPI and reviewed; the final version/date label changed only the approved page-one box, and pages 2–6 were byte-identical to the independently inspected draft renders. The visual review reported no clipping, overlaps, unreadable mathematics or missing citations. This is the preserved actual [render-quality record](RENDER-QUALITY.json), not a newly performed render. Its pending-publication status describes the moment at which the artifact was sealed, not a journal submission.

- Editable LaTeX: 15,386 bytes, SHA-256 `365745ac47bb1b280a9109497b85160184324f16dc53c8144f3bf32fedc09990`.
- Bibliography: 1,654 bytes, SHA-256 `a41b513aa8a8343cb609229625a354a300abc895e62b93d19762a8a2a3b71dc3`.
- PDF: 225,749 bytes, SHA-256 `573b42790a4a2661f15c6af45fb843ed21c42522a95f0b9387c84ce0a9badcc1`.
- [Sealed artifact checksums](SHA256SUMS).

## Rebuild

With a configured TeX distribution providing amsart, amsmath, amssymb, amsthm, hyperref and BibTeX (amsplain):

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape paper.tex
```

The reviewed PDF bytes are preserved exactly; other TeX distributions may produce different serialization timestamps or object IDs. No unrelated proof source, raw private log or unreviewed Stage 7 result is included.
