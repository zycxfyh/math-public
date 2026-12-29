# Six-symbol non-lifted anticodes: exact replay

For n=6, d=2, maximum 24 outside common ordered four-symbol
subsequence cylinders and arbitrary radius-one Ulam balls. The 16
identity-containing extrema form four exact symbol-relabeling classes,
each of size 120, for 480 labeled families. This is the same restricted
finite question as the [five-symbol result](../../../preprints/p073-ulam-n5/README.md)
but on six symbols; it is not the separate unrestricted conjecture
nor the general n,d classification.

[Original bounds and completeness](UlamSixResult.lean),
[attainment and catalogue validity](UlamSixValidity.lean),
[exact four classes](UlamSixOrbitDistinct.lean),
[normalization and 480 global families](UlamSixGlobalCount.lean),
[120 per class](AuditUlamSixExact.lean),
[native audit](AuditUlamSix.lean).

The replay uses the existing parent Lake project (identical Lean
4.38.0-rc2 / Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc)
and the two original core modules. From the parent
lean/p073-ulam-n5 directory on a POSIX Bash host:

```sh
lake update
lake exe cache get
bash n6/replay.sh
```

The driver checks the SHA-256 of all 105 proof sources and exact
dependency revision, then stages the exact source closure in a
temporary build directory and compiles one module at a time in the
recorded order. No new persistent core or second Mathlib dependency
tree is introduced. The [public kernel replay](https://github.com/zycxfyh/math-public/actions/runs/52513422060/job/162464677004)
checks the five- and six-symbol catalogue declarations together. See [native verification](VERIFICATION.md).
