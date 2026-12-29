# Wild-matching Ramsey stability

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The 37 Lean sources are the exact verified native dependency projection of eight qualified batches; original module names, byte hashes and dependency order are preserved. The driver checks the source digests and dependency pin before sequential compilation. Previous compilation was on Linux pinned to the same Lean and Mathlib. [Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677011) checked 33 catalogue declarations. ForestPeel's historical candidate comment is retained unchanged because its exact source was later accepted by the native kernel; see verification receipt.

[Verification](VERIFICATION.md) and [sanitized actual receipt](VERIFICATION.json).

[Leaf-transfer increment receipt](LEAF-VERIFICATION.json) and [universal-role amalgamation receipt](UNIVERSAL-VERIFICATION.json).

[Additive mixed-composition verification](COMPOSE-VERIFICATION.json).

[Logarithmic and polynomial sandwich verification](SANDWICH-VERIFICATION.json).
