# Replay

Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The script checks source digests and the exact dependency revision, then
compiles all 77 modules in the recorded order, including both independent audits.
All branch, coloring, cover and cylinder witnesses are checked by Lean.
The optional `node generate.mjs NEW-output-directory` writes discovery
certificates to a separate new directory and is not required for replay.
Fresh public-checkout replay has not yet been performed.
See [verification](VERIFICATION.md).
