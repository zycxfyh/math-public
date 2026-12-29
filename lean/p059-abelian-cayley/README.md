# Replay: Abelian Cayley orientation

Lean 4.38.0-rc2, Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc.

```sh
lake update
lake exe cache get
bash replay.sh
```

The script checks exact source/license/NOTICE bytes and current Mathlib/Lean pin, repairs only missing official additive cache objects with exact package sources, then builds the eight upstream files and thirty-seven accepted research sources. This public replay recipe was assembled from the actual qualified native dependency and build order; no fresh public checkout replay is claimed.

Let G be a finite additive Abelian group, D an inverse-closed generating set of elements with 0 not in D and x != -x for every x in D. The actual native SimpleGraph has vertices G, adjacency y-x in D, degree |D|. There is a translation-invariant orientation with exactly one direction on each edge and a directed walk of length l between each ordered pair, satisfying l*(degree(x)+1)<3*|G|. Consequently its shortest directed path diameter is at most floor((3|G|-1)/(|D|+1)), strictly below the real number 3|G|/(|D|+1). Every valid generating inverse-pair splitting A containing zero with A intersect -A = {0} gives the same walk bound for the symmetric Cayley graph defined by A union -A. Finite total order produces such an A from D. No Hamiltonian hypothesis is needed in this subclass. No noncommutative, involution-generator or general graph claim.

Exact unmodified upstream files: four from [CSLib](https://github.com/leanprover/cslib/tree/b4c4db6e49352b4aafc625fd2a1e793002aca4dd) and four from [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/57deffba5aa1438aa6968467c097315681bf5033), including the imported Kneser theorem, plus two exact official Mathlib files at [b7808c32e98265187e4a9da8ff7380cebbf94efc](https://github.com/leanprover-community/mathlib4/tree/b7808c32e98265187e4a9da8ff7380cebbf94efc) preserved under native-mathlib-cache-source/. All ten upstream .lean files and three LICENSE files independently matched the pinned public raw sources byte for byte. Exact CSLib Frontier NOTICE retrieved from the same revision is included, and copyright headers retained. These are unmodified source dependencies and not five additional research proofs; none is counted as our own research module. Actual compatibility was verified with the current b7808 Mathlib, not the Frontier manifest's other Mathlib revision 3b556f815b813d7d43e156c4ffc2c07abb413ce0. The two official additive modules were absent from the selected package object cache; actual qualification compiled only those missing objects, preserving the existing package. Do not put the partial native-mathlib-cache-source tree on LEAN_PATH because that can shadow Mathlib.

[Verification](VERIFICATION.md).
