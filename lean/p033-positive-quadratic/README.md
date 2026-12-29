# Replay

Pinned Lean 4.38.0-rc2 and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
From this directory, initialize the declared Lake dependency and obtain
the official cache:

```sh
lake update
lake exe cache get
bash replay.sh
```

The replay checks SHA256SUMS and the Mathlib revision, then follows the
original single-process BUILD_ORDER.txt, including all five independent
audit imports. [Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677013) checked 25 catalogue declarations. See
[verification](VERIFICATION.md) for the original native results.

The current project contains exactly 30 accepted source modules, including the five-module principal-rank and full homogeneous identity increment and the ten-module constants/zero-coordinate increment (two previously qualified support modules plus eight further modules).
