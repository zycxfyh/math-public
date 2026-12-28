# Formal proof artifact

Lean 4.38.0-rc2 (f0762daa887268d43a6198ba4c4eed7f8e3ad59b), Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. Original [P076 graph-family source](https://github.com/zycxfyh/math-public/tree/30945a7d02ec8aa3500b80ca1c5f10e9f3671a53/lean/p076-connected-isolation). The exact-connectivity extension has 13 additional native modules (five uniform, eight heterogeneous); the exact combined [public proof](https://github.com/zycxfyh/math-public/tree/001ce52b41cdef49786d4260873400c02a27c5e4/lean/p076-connected-isolation) is frozen at commit 001ce52b41cdef49786d4260873400c02a27c5e4.

## Verified evidence

- Base source archive SHA-256: a0b1616eaaf115ffedcb8d0023d9b4691ab3d098908c55bdc5ee9d563ff93785 (10 qualified Lean files).
- Base full qualification archive SHA-256: 7c03ad85f9d709c7b4b6ab4412d78c16b0cfdfe1d0ef787812a80b3bdbe6a45b (includes three additional probes).
- Uniform exact native archive SHA-256: 44bc165c4d860422ed432bc53f565438507e620381ec187d2c2e19e8994b1c02.
- Uniform kernel receipt: 19837f9f0b6834bcd4f007b9921bd07352be3247a3fe907bca2de4a85790adb8.
- Uniform verified manifest: 4f917bee980c14ca8206a178af251f1ebd3acccc536588a40364b29031b3f027.
- Heterogeneous exact native archive SHA-256: 17e0ba7b305794e16e88cac1904689f8f71fff2c4ef5bdc3e8dbd87db6e6c4f6.
- Heterogeneous kernel receipt: 2d40af8d9a31874692063b7a3da24782a8adee072ad00072ce546b6282811e4e.
- Heterogeneous verified manifest: cbe74fecf1719f85d25d75aea2e053f0462cfe0773ca1068c4efdd27b4ccd717.

All four archive CRCs checked. Each archived Lean source was matched byte-for-byte against the actual qualified local source (including the optional old probes, not in the 23-module main closure). Native audit reports: 32 base, 30 exact uniform, 38 variable extension (standard axioms or subset). Independent publication audit passed. The combined public source manifest SHA-256 is df49451c5a9418b69a1dd3823afdb5c17a102b10f258c5ff81613c9d2f0b087b; [native verification receipt](https://github.com/zycxfyh/math-public/blob/001ce52b41cdef49786d4260873400c02a27c5e4/lean/p076-connected-isolation/VERIFICATION.md) SHA-256 is 99c879300ab4ac454ee521d363e94b89df18b5d5e806b3835609e81260d67822. All 23 public source blobs were matched byte-for-byte to the qualified local sources. Alternative external checker and fresh public replay have not been performed.

The exact compilation order is the existing ten base modules (BlockCore, VertexConnectivity, EdgeConnectivity, NativeAnswer, BoundaryControls, ConnectedExtremal, OptimizedFamily, LargeConnectivity, Examples, AuditIsolation), then:

1. ExactCutCounting
2. ExactConnectivityLower
3. ExactConnectivityUpper
4. ExactControls
5. ExactIndependentAudit
6. VariableParameterOptimum
7. UniformActualOptimum
8. VariableGraph
9. VariableIsolationVertex
10. VariableEdgeLower
11. VariableEdgeUpper
12. VariableActualOptimum
13. VariableIndependentAudit

For the public replay, follow the [README](https://github.com/zycxfyh/math-public/blob/001ce52b41cdef49786d4260873400c02a27c5e4/lean/p076-connected-isolation/README.md) in that directory: lake update, lake exe cache get, bash replay.sh. The native archived qualification, not a new public-checkout replay, supports the acceptance claim.

Terminal claims: BlockIsolation.exact_uniform_original, BlockIsolation.uniform_actual_minimum, BlockIsolation.Variable.exact_variable_original, actual_variable_minimum, exact_native_order_comparison, exact_native_small_orders, actual_small_control.

## Version 0.2 extension

Prior exact uniform/heterogeneous [proof](https://github.com/zycxfyh/math-public/tree/001ce52b41cdef49786d4260873400c02a27c5e4/lean/p076-connected-isolation) and [v0.1 manuscript](https://github.com/zycxfyh/math-public/tree/ff51e9af7aa3f026e9306c0e4ca8007b8cde334a/preprints/p076-connected-isolation/v0.1) are unchanged. The new exact general high-edge [proof](https://github.com/zycxfyh/math-public/tree/a4a1cd3cb007897e191317a3e810248dab765077/lean/p076-connected-isolation) was publicly frozen at commit a4a1cd3cb007897e191317a3e810248dab765077. Four additional actual Lean modules (BalancedConnectorCapacity, GeneralVariableOptimum, GeneralVariableControls, GeneralVariableIndependentAudit) complete the joint 27-source closure. New archive: 564a6f156a9d914093974c9f3e0a8a67fa0331a0a648802442e9f3ad74c736b2 (27 members, 499831 bytes, CRC pass, four verified source files byte-identical); final kernel receipt 8d972bcf67ba75df44e83d4a914d0f4634d8e253827d5829fb75fd446adacbea; verified manifest a5fb7eb51284e20cb847576392b36421f31f324f538026f41d26c9c72843ade3. All 27 publicly committed Lean file blobs were independently matched byte-for-byte with the actual qualified Windows source; joint source manifest be14d6ffd48305803bada5c6fda42a2fb6560e9c5fc0505f8e38060493d75570; joint native [verification receipt](https://github.com/zycxfyh/math-public/blob/a4a1cd3cb007897e191317a3e810248dab765077/lean/p076-connected-isolation/VERIFICATION.md) 9e2fb8f683ecccaaf0668b9fae99766fc0f98d1ad9cd9db19b99336649e6b697. Historical four-module qualification reuses the exact 23 predecessor compiled objects and includes 23 standard-axiom reports; no external checker or fresh public replay occurred. Native controls include lower-order rejection and low-edge scope rejection. The new terminal declarations are BlockIsolation.Variable.original_high_edge_family_order and BlockIsolation.Variable.general_actual_attained, with explicit native IsLeast and exact λ/κ/isolation witness. For current replay, use the new [README](https://github.com/zycxfyh/math-public/blob/a4a1cd3cb007897e191317a3e810248dab765077/lean/p076-connected-isolation/README.md), the same pinned Lean/Mathlib and joint replay script.

## Version 0.3 low-edge and fixed-total extension

Prior [v0.2 manuscript](https://github.com/zycxfyh/math-public/tree/dd738c84ba25a018b30db0d99293385b910bc13e/preprints/p076-connected-isolation/v0.2) is unchanged. The joint [32-source proof](https://github.com/zycxfyh/math-public/tree/68a141925440a3417e77da989d20d8a550d5de48/lean/p076-connected-isolation/) is publicly frozen at commit 68a141925440a3417e77da989d20d8a550d5de48. Five actual new modules (LocalHyperbolaOptimum, AbundantBlockMinimum, FixedTotalSmallEdge, FixedTotalBalanceCounter, LowEdgeIndependentAudit) reuse the precise earlier 27 source/objects. Full native qualifier archive SHA-256 1395a3218a6b8c78cd74e21555c13961322c4dc3c77ef8223a03c59e80c5c14f (29 members); exact source-only increment 00d09de8db8b62ddb5601b5ad2b2eee382c9c1400f9404408d18d110936a1021 (8 members), both CRC pass and independent byte-level five-source check. Native receipt da91adcb13c9cb22c859f605acf67496f1510c423e1ae7f8a8fdda2471ce2370 and verified manifest 7f6f4c893d7326ee580a9e5e0caca63896ddb80f33ba088a99ab221fbfa9cc3c; independent audit log 1fe090fbc45dc0baba0cd89f2f8b1d30ca3c4ffe6c6adcf10e1898430c9f8437. All 32 public committed source blobs matched byte-for-byte against the qualified local sources, observed combined manifest SHA-256 0cbc71dffcb8e45c1338a7bd3d13adcbd283aae637a882c21df0364446c2cd97, public [verification receipt](https://github.com/zycxfyh/math-public/blob/68a141925440a3417e77da989d20d8a550d5de48/lean/p076-connected-isolation/VERIFICATION.md) SHA-256 4e5184b2fa5b6f8ba2102be11e094b7b6e3adf9799a396fb31711ef8fde4fdf6. The historical extension has 31 actual standard axiom reports including rechecks and final independent import of 15 results. No alternative external checker or fresh public replay was run.

Main added declarations: fixed_support_lower/attains, local_pair_minimum, local_actual_minimum, abundant_blocks_minimum, fixed_total_nonempty_iff, small_fixed_balanced_minima, fixed_total_balance_failure, global_counter_parameters_minimum, all in BlockIsolation.Variable. The last is important: the fixed-total imbalance does not imply a global balancing failure. The local gate guarantees edge threshold at least the required value, not exactly it.

For the full current replay use the [public README](https://github.com/zycxfyh/math-public/blob/68a141925440a3417e77da989d20d8a550d5de48/lean/p076-connected-isolation/README.md) with the same pin, lake update, lake exe cache get, bash replay.sh. Earlier source commits and versions above remain historical immutable evidence.

## Reproducible manuscript

MiKTeX 25.12, pdfTeX 1.40.28 and BibTeX 0.99e. Run from this folder:
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    bibtex --disable-installer paper
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex
    pdflatex --disable-installer --disable-write18 --interaction=nonstopmode --halt-on-error --file-line-error paper.tex

Alternative actual Typst engine 0.15.1 (Python binding 0.15.2): compile paper.typ to paper-typst.pdf. Manuscript source manifest verified and BibTeX/TeX/Typst matching through the existing native citation tool.
