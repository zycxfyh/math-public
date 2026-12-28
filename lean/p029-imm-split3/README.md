# Replay

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The script checks every source digest and the Mathlib revision, then
compiles all 35 modules in order, including the three independent
imports. No historical exhaustive census is required. See
[verification](VERIFICATION.md). Fresh public-checkout replay has
not yet been performed.
