# Exact squared ell-two balanced partitions of bipartite graphs

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. This is the full exact source-only projection, including original pinned replay, source manifest and independent finite-DP comparison script. To prepare an exact Lake project in this directory:

```sh
lake update
lake exe cache get
export LEAN_BIN="$(elan which lean)"
export MATHLIB_PROJECT="$PWD"
bash replay.sh
```

The replay checks the exact native Lean and Mathlib pin and source manifest; historical native qualification is verified, not a fresh public checkout replay. The optional source script `node verify-profile.mjs` verifies a bounded exact-integer DP comparison, not the mathematical proof. See [scope and exact result](SCOPE.md), [verification](VERIFICATION.md) and [sanitized receipt](VERIFICATION.json).

## Analytic increment (20 native modules overall)

The original nine-module archive, source manifest and replay remain unmodified. After the exact base replay above, use the original incremental script:

```sh
bash ANALYTIC-REPLAY.sh
```

It verifies the nine prior source hashes and all original increment members, then compiles the eleven increment modules in the recorded order. [Analytic scope and proof](ANALYTIC-SCOPE.md), [sanitized increment qualification](ANALYTIC-VERIFICATION.json), [combined source manifest](COMBINED-SOURCE-SHA256SUMS). Read the original source and increment manifests separately for replay. No fresh public-checkout replay is claimed.
