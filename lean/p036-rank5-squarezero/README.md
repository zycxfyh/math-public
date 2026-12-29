# Replay

Native Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
The 52 exact accepted local modules consist of the 19-module
codimension-one canonical-basis proof, a separate six-module
codimension-two Suttles subquotient obstruction, and an eighteen-module
arbitrary-ambient closed-field canonical-basis theorem when dim S <= 3,
five further modules extending this theorem from arbitrary ground fields,
and four modules proving a plenary degree bound from a family flag.

```sh
lake update
lake exe cache get
bash replay.sh
```

The driver checks all 52 source hashes and the exact Mathlib pin, then
compiles the accepted modules in dependency order. A fresh public
checkout replay has not yet been performed. Exploratory uncompiled
candidate sources, private logs and native objects are excluded.

See [verification](VERIFICATION.md).
