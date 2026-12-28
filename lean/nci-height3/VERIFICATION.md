# Historical exact height-three verification

Native Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`;
no Mathlib dependency. Sixteen proof modules plus an independent import
were accepted; 242 named mathematical declarations were audited (170
theorems, including 14 small controls). The successful native compiler
time was 14.647 seconds. Axiom reports contain only the usual
`propext`, `Classical.choice`, `Quot.sound`.

- Exact source archive SHA-256: `9fbb85929c71af0b1241c1427eb9ca987df96547fc60a5a71b3abf0493c2ff0c`.
- Full historical verification archive SHA-256: `477278e925cd568722e026966e5d3a90c7d2f7f9f97db931a89f5aebada27590`.
- Historical kernel receipt SHA-256: `a84a7d79b5e5d0892d8a768d21d8a0c2a5f637dd5466750a5cfbe77990d31ca5`.
- Independent native audit log SHA-256: `8573211ca4f20a319a655c520ced2d498d37d91090204e394ee3d974e75ad3cd`.
- Final original-family theorem source SHA-256: `19be0715af74518c8f1113d8b93d532f207c9bc379f5258374f41e300a4ad65e`.
- Public source manifest SHA-256: `3cd9d5cd2dff5df2f4b18ffe15ca3509f09933f023639758a7c71832e543f726`.

The same exact Lean version's independent export of the two original
final theorems and fourteen controls was checked separately by nanoda
and con-ron: the export's SHA-256 is
`cae818c9cae9b013246ec3f227546ae0665938523662c8badd27b8cea37f9285`.
The tools checked their respective dependency-closure declaration
counts, 2946 and 2632; both exited zero. Removing permission for
Classical.choice caused rejection, and changing an original theorem
header also caused a type mismatch rejection. Both controls exited one.
The exact independent-checker receipt has SHA-256 `b1f095a56ae6a8ef4a39393011c635fb3fd035128ca17b3fd79b62bab7fb829f`.
This does not mean every one of the 242 named declarations was
individually selected for external replay.

Historical private archives, raw exports and full logs are not
publicly redistributed. The exact new Lean source, actual audit
consumer, and native build order are in this public repository.
A fresh public-repository replay has not yet been executed.
