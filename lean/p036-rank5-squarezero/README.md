# Replay

Native Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
The exact 19 accepted local modules use original nonassociative bilinear
multiplication and explicit algebraic-closure scalar extension.

```sh
lake update
lake exe cache get
bash replay.sh
```

The driver checks all 19 source hashes and the exact Mathlib pin, then
compiles the accepted modules in dependency order. A fresh public
checkout replay has not yet been performed. Exploratory uncompiled
candidate sources, private logs and native objects are excluded.

See [verification](VERIFICATION.md).
