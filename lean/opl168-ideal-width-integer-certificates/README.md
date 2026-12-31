# Conditional integer certificates and width-two compression for tree-drawing questions

[Original question](https://problems.talksofrecord.com/problem/complexity-of-minimum-width-ideal-tree-drawings/). Biedl, JGAA 21(4), 2017, DOI 10.7155/jgaa.00432. Bound proof adapts Anne Baanen Matrix.det_le; explicit Apache-2.0 attribution/license included. [LICENSE-Mathlib-Apache-2.0.txt](LICENSE-Mathlib-Apache-2.0.txt) [THIRD-PARTY-NOTICE.md](THIRD-PARTY-NOTICE.md)

Finite rational active-system separation, original nonsingular row selection, signed integer scaling and factorial coordinate bounds; fixed at most two columns rank compression preserving order, orientation and point-on-closed-segment membership. Conditional algebraic and width-two geometry statements only; not arbitrary segment intersection, full tree drawing, general width, NP membership or hardness.

[Native terminal](OPL168BoundedSystem.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). Exact accepted source only; 15 modules, 27 distinct audited declarations, standard axioms or subsets and zero sorry. Rejected controls are text only, excluded from successful build. Public clean replay is separately qualified.


## Finite geometry and decision extension

For supplied finite parent/order relations and fixed integer x in a positive width interval, a rational ideal geometry exists iff a bounded integer-height grid exists, with factorial bound n! max(1,W−1)^(n−1); exact six geometric constraints and finite decidable verification. Earlier algebraic, width-two rank and all closed intersection scopes retained. No tree encoding/combinational validity or polynomial bit-complexity verification or NP classification. Fixed relations and positive width only; not full unrestricted drawing problem.

[Exact terminal](OPL168FiniteVerifier.lean) · [Combined qualification](NATIVE-PUBLIC-VERIFICATION.json). 11 newly included accepted modules and 42 new catalogue declaration records; original scopes retain their exact source and receipts. No full NP claim.
