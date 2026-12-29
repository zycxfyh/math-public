# Uniform threshold 537

For every natural s>=537, an exact native theorem gives a finite simple cubic 3-vertex- and 3-edge-connected graph with 153s edges and no connected s-partition. Residue-specific sufficient guards for residues 0/1/2 are 462/385/539. At s=537 there are 82,161 edges. This is not a least threshold claim. The 154-vertex skeleton uses three Georges-Kelmans minus-root copies; the prior non-Hamiltonian graph is not a new discovery.

Pinned Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Fifteen exact source/object pairs: nine actual new or affected modules checked, six previously verified independent pairs (five Georges modules and EdgeGraph) reused unchanged. [Actual scope](VERIFICATION.md), [native terminal](Conjectures/ConnectedEdgePartitions.lean), [fresh consumer](ThresholdAudit.lean), [62 actual standard/subset/no-axiom reports](AXIOMS.txt), [exact source projection and archive hashes](PROJECTION-RECEIPT.json), [qualification receipt](THRESHOLD537-RECEIPT.json). One missing-official-cache diagnostic was corrected; no old proof rebuilt or raw logs published.

Original [MIT license](LICENSE), prior Hossain/Claude formalization of the Davis/Claude construction pinned at 27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16; [historical attribution](../threshold802/prior2008-UPSTREAM_PROVENANCE.md). Georges 1989 DOI 10.1016/0095-8956(89)90012-9, smallest prior graph DOI 10.1090/mcom/3701, exact graph data as cited in VERIFICATION.md. Prior [579](../threshold579/README.md) and all earlier sources retained unchanged.

Replay from this pinned directory with official Mathlib cache: `lake exe cache get`, `sha256sum -c SOURCE-SHA256SUMS.txt`, `bash replay.sh`. No new public-checkout replay claimed.
