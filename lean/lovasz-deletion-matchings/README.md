# Replay

Native Lean 4.35.0, exact Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The source manifest and recorded build order contain the shared
33-module minimum-seven development, the 13-module basis catalogue,
the five-module order-thirteen/four-deletion development and eleven
further modules proving exclusion through eight. Shared proof
dependencies are included once. The driver checks the exact Mathlib
pin and source digests, then compiles the native modules with a
single Lean process per module. The earlier qualification used
separately compiled base objects; this driver requalifies those
sources rather than demanding coincidentally identical object files.
A fresh public checkout replay has not yet been performed.
See [verification](VERIFICATION.md).
