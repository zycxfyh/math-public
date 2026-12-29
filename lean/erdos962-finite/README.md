# Replay

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
From this directory, obtain the declared pinned dependency and official cache:

```sh
lake update
lake exe cache get
bash replay.sh
```

The build order starts with the 40 modules for the original value at
ten million. The nine further modules check the additional interval and
the jump at 11,687,025. The two source manifests keep the original
40-file digest intact. Both the certificate and its checker are in Lean.
See [verification](VERIFICATION.md) and the
[mathematical statement](../../preprints/erdos962-finite/README.md).
