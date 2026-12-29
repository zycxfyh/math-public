# Replay the split IMM classification

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

The [GitHub workflow](../../.github/workflows/lean.yml) accepts the group
`p029-imm-split3`. It verifies source digests, builds the modules, checks
the owners and axioms of the catalogue entries, exports their dependencies
and runs LeanChecker. See the [CI guide](../../ci/README.md).

For a manual source build on a suitable Linux host, run the following
commands from this directory.

```sh
lake update
lake exe cache get
bash replay.sh
```

The script verifies the pinned Mathlib revision and both manifests before
compiling the 35 original modules and the 12 arbitrary-field modules in
[dependency order](BUILD_ORDER.txt). The [original manifest](SHA256SUMS)
is unchanged. The [additional manifest](FIELD-SHA256SUMS) covers the new
sources and the combined build order.

See the [statement](../../preprints/p029-imm-split3/README.md),
[proof catalogue](FieldCatalog.lean), [geometric parameters](FieldGeometry.lean),
[independent consumer](FieldAudit.lean) and [verification record](VERIFICATION.md).
