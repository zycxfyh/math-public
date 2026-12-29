# Five- and six-symbol Ulam anticodes

Use `bash replay.sh` for five symbols and [the six-symbol driver](n6/README.md)
for the extension. The [public workflow](../../.github/workflows/lean.yml)
checks all 180 distinct modules together. Two modules occur in both builds.

## Five-symbol replay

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
[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677004) covered 18 declarations across both sizes.
See [verification](VERIFICATION.md).
