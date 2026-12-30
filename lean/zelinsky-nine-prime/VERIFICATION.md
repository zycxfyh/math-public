# Native verification

- Lean 4.35.0, `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Actual 12/12 base modules and 18/18 incremental tail modules
  accepted. All inherited 12 source/object hashes were retained.
- Base: three certified root cases; independent audit eight declarations.
- Tail: ten root cases, six additional children, four gcd exclusions,
  two terminal controls; independent audit sixteen declarations.
- Public source manifest SHA-256: `5013619717ec0a896c2e0e6e3556f1867c3c02c743b97e8831e68ce4b9dd802f`.
- Original base source archive SHA-256: `58334096e079a010dfca25df3099338c0cdb3a38c307d8c66048b6bb13e476af`.
- Original base full verification SHA-256: `7ea6bcd45261acb02e21e414336f9db2f0c54aee0f0b480bbd4509e7f5e6e616`.
- Base receipt SHA-256: `34f919353c5b020c583938930572aa6b060175845fb8205021d292aaea5768d0`.
- Base independent audit SHA-256: `cfdc64d95ca3116d404dadf5420f5b55f0a5804b1354515a6348ded740d0e935`.
- Original tail source archive SHA-256: `58b251696c7288cb11bda612a132a1fc468e20011b60cd09ff9c841884a772ca`.
- Original tail full verification SHA-256: `f2edd532f99b295f3334b482d2115f607d4366b4a5fc5e03237f3f432b8ed6f2`.
- Tail receipt SHA-256: `fdd81fd65450cb3515947dd1ad30b5c2f674367679de830c749502128f40e406`.
- Tail independent audit SHA-256: `e780b195c0c9fa0ab8f473e8273744268ea45c12522b9aeac5b459c788719512`.
- Base result source SHA-256: `03ae59e730da97fac7e77eb7ea24b61dc97915ccac6546e2016072239679f584`.
- Tail result source SHA-256: `8787cb7918883ed72197381d5d422b8c6e7acc642fcd2c580625d29761a0fc89`.

All queried theorems depend only on the usual three Lean axioms.
Base independent audit:

```text
'Zelinsky.NineDraft.nine_prime_without_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.baseRootG1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.baseRootG3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.baseRootG5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.original_counterexample_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.primitive_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.terminalCan_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.fastEmpty_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Tail independent audit:

```text
'Zelinsky.NineDraft.nine_prime_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.p3_tail_exact_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.nine_prime_without_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.original_counterexample_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.checkedClosed_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.verifiedTail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q19' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG3Q31' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG5Q11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG5Q17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG5Q23' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zelinsky.NineDraft.tailRootG5Q29' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Fresh public-repository replay, an external independent checker, and
Lean 4.38 requalification of this source closure remain unperformed.

## Subsequent partial gap-three (3,11) refinement

Original primitive non-deficient natural n with exactly nine distinct prime factors and no prime factor p satisfying p^(v_p(n)+1)<2*rad(n): actual increasing support and exact value/prime membership/coverage start (3,5), (3,7) with gap3, or (3,11) with gap3 and fourth-prime prefixes (3,11,13,17), (3,11,13,19), (3,11,17,19). Sixteen small child continuations certified empty, three exact next-prime lists, generic partial head rule; three large retained prefixes not certified empty or realizable. No full nine-factor conjecture, earlier (3,5)/(3,7) retained. Prior Mittal-Newton arXiv2612.40701v1 Sections 2-3. Three actually accepted modules (in order: Q11PartialCertificates, Q11Refinement, IndependentQ11Audit), 29 accepted reports and 23 fresh distinct standard-three reports, 28 exact inherited source/object pairs with no old theorem recompilation. Intentional false emptiness was rejected. [Exact new source manifest](Q11-SHA256SUMS), [native qualification](Q11-PUBLIC-VERIFICATION.json) and [scope](Q11-SCOPE.md). Reuse the exact pinned previous objects on LEAN_PATH for this increment. Fresh public repository replay remains unperformed.
