# Replay

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
From this directory, obtain the declared pinned dependency and official cache:

```sh
lake update
lake exe cache get
bash replay.sh
```

Replay uses the 257 native source modules in the original
successful BUILD_ORDER.txt, including the final original-definition
bridge, and checks the source and dependency digests. Certificate
data is in Lean sources. A fresh public-checkout replay has not yet
been run. See [verification](VERIFICATION.md).
