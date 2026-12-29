# Replay

The pinned project uses Lean 4.38.0-rc2 and Mathlib
b7808c32e98265187e4a9da8ff7380cebbf94efc. From this directory:

```sh
lake update
lake exe cache get
bash replay.sh
```

The script checks the source digests and the exact Mathlib revision.
It follows the recorded 26-module build order, including all 16
disjoint groups and the independent import. The certificates are in
the Lean source and do not rely on an external generator.

The optional discovery script `node generator.mjs` enumerates integer
candidate plane intersections and emits their disjoint-cover witnesses
to stdout. It is not a trusted checker; its cost histogram is not
the complete real minimum-cost histogram. This is not required for
proof replay. [Public LeanChecker replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677109) checked 3 catalogue declarations.
See [verification](VERIFICATION.md) for the recorded native run.
