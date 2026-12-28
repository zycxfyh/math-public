# Replay

Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The script verifies source digests and the exact Mathlib revision and
compiles all 32 native symbolic-proof sources (ten original, five uniform, eight heterogeneous, four general large-threshold, five low-edge) in recorded order,
including the independent audit. No finite graph search or external
computation is needed. Fresh public-checkout replay has not yet been
performed. See [verification](VERIFICATION.md).
