# Sharpened sufficient thresholds for nonexistence of connected edge partitions

This is a derivative of the MIT-licensed exact upstream source at
27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16, not an independently invented counterexample construction. See [original MIT license](LICENSE), [provenance, mathematical increment and precise scope](UPSTREAM_PROVENANCE.md), [upstream raw digests](UPSTREAM_SHA256SUMS.txt), and [exact modifications](PATCH.diff). Four upstream Lean modules are unmodified, two revised, one independent audit added. The nine previously published separate Section 6 sufficiency modules are unchanged.

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory:

```sh
lake exe cache get
bash replay.sh
```

If preparing a new dependency checkout, obtain the pinned Mathlib first (the exact upstream lake-manifest is retained) and its cache. [Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677112) checked 7 catalogue declarations. Historical accepted native proof and [sanitized verification](VERIFICATION.json) are exact. No source outside this dependency projection or compiled objects and private logs are distributed.
