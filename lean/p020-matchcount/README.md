# Replay

Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.
From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The script checks source digests and the dependency revision, then
compiles all 80 modules (54 prior, six rank-two r=1, four r=0 bounds/reduction, eleven exact r=0 selection, five ordered r=0 extensions) in the recorded order, including the
independent native table audit and the legal-path cost proof.
The optional bounded `node generate.mjs n k ann|none depth NEW-output-directory`
discovers certificates and is not required for replay. No fresh
public-checkout replay has yet been performed. See
[verification](VERIFICATION.md).
