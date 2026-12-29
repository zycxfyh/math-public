# Replay

Lean 4.37.0-rc1; pinned OreOddTrees upstream
f22bd4e2e50ad8d8960b8489687caab82c13e7f5 and Mathlib
31ce06eaadf4a200c0e1407c5f10953cf606b8f8 are in the original
Lake manifest. Populate its exact dependency cache, then run:

```sh
bash replay.sh
```

This builds the original MathResearch library and checks its entry.
The optional `bash replay.sh --independent` also needs the matching
leanexport, nanoda_bin and con-ron tools; the historical audit
driver regenerates the eight-declaration proof closure locally under
.lake/audit. No raw proof export or previous run files are included.

[Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677094) checked 8 catalogue declarations.
See [verification](VERIFICATION.md).
