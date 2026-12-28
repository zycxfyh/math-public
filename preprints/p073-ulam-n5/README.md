# Five-symbol Ulam anticodes outside lifted balls

A family of permutations of five symbols is an anticode of diameter
at most two when every pair has a common subsequence of length at
least three. A cylinder with two free symbols fixes the relative order
of the remaining three. A radius-one Ulam ball has a common center
with each member sharing a subsequence of length at least four.
These are precisely the two lifted-ball parameter choices with
free-symbol count plus twice the radius equal to two.

The exact maximum for anticodes contained in neither type of lifted
ball is **18**. The upper bound in fact needs only exclusion of
cylinders: every five-symbol anticode of diameter at most two has
at most eighteen members or lies in a cylinder. A verified
18-member family lies outside both cylinder and radius-one families.

Normalize a nonempty anticode by relabeling one member to the identity.
The finite adjacency relation on all 120 permutations is verified
against the common-subsequence predicate. The proof covers every
clique through a binary include/exclude certificate, with leaves
either contained in a fixed cylinder or bounded by a coloring into
independent sets. Native mathematical soundness and exact kernel
checks discharge each branch. The final interface uses increasing
positions in both permutations and equality of their corresponding
symbols for the actual longest-common-subsequence condition.

## Sources and prior work

Yubo Sun, Xiaochen Zhao and Gennian Ge,
[The Ulam diametric problem for permutations: structure, exact bounds,
and stability](https://arxiv.org/html/2612.40620v1) (24 December 2026),
Example 2 gives the size-18 family used here: two fixed symbols have
a specified order, with at least two of the other three preceding
the first fixed symbol. Their Section 6 asks for the exact
maximum and characterization outside lifted balls. The matching
upper bound above, and the direct verification of exclusion from
both types, concern only n=5,d=2.

Pat Devlin and Leo Douhovnikoff,
[Diametric problem for permutations with the Ulam metric
(optimal anticodes)](https://arxiv.org/abs/2403.02276),
JCTA 212 (2025), 106002, report direct computations for unrestricted
anticodes (arXiv Section 5). That is a different family from the one with
all lifted balls excluded here. A classification of the
non-lifted-ball extremizers and the general n,d problem remain open
in this development; no novelty priority is asserted.

## Formal proof

[Original LCS and final bound/existence](../../lean/p073-ulam-n5/UlamLCS.lean),
[stronger noncylinder upper](../../lean/p073-ulam-n5/UlamResult.lean),
[certificate soundness](../../lean/p073-ulam-n5/UlamCheck.lean),
[explicit witness](../../lean/p073-ulam-n5/UlamWitness.lean),
[independent audit](../../lean/p073-ulam-n5/AuditUlam.lean),
[replay](../../lean/p073-ulam-n5/README.md) and
[verification](../../lean/p073-ulam-n5/VERIFICATION.md).
Lean 4.38.0-rc2, source version 2026-12-28.
