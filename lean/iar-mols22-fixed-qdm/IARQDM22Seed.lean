/- Rosin 2611.16299v1 §8.1 exact 23 x 6 row expansion of R,T R,T² R,F.
   Entries 21 are the original infinity, not field residues. The value used
   for those erased holes is zero in C.
   UNCOMPILED candidate. -/
import IARQDM22Core

set_option autoImplicit false
namespace IARQDM22
open scoped BigOperators

def seedRaw : List (List Nat) := [
  [21, 0, 0, 0, 1, 4],
  [0, 21, 0, 1, 0, 16],
  [0, 0, 21, 4, 16, 0],
  [0, 1, 4, 21, 14, 14],
  [1, 0, 16, 14, 21, 14],
  [4, 16, 0, 14, 14, 21],
  [0, 6, 16, 3, 11, 8],
  [4, 0, 12, 2, 6, 8],
  [3, 1, 0, 2, 11, 12],
  [0, 4, 6, 16, 12, 3],
  [12, 0, 1, 6, 4, 3],
  [16, 3, 0, 6, 12, 1],
  [0, 7, 11, 14, 3, 17],
  [8, 0, 7, 20, 14, 6],
  [7, 2, 0, 12, 5, 14],
  [0, 10, 3, 0, 7, 11],
  [6, 0, 13, 8, 0, 7],
  [19, 12, 0, 7, 2, 0],
  [0, 11, 19, 7, 18, 5],
  [0, 18, 12, 6, 9, 15],
  [0, 3, 9, 8, 5, 20],
  [0, 2, 13, 17, 1, 18],
  [0, 5, 1, 18, 20, 10]
]

def rawAt (r : Row) (j : Col) : Nat := (seedRaw.getD r.val []).getD j.val 0
def seed (r : Row) (j : Col) : C := (rawAt r j : C)

theorem seed_shape : seedRaw.length = 23 ∧
    seedRaw.map List.length = List.replicate 23 6 := by decide +kernel

theorem seed_hole_exact : ∀ r : Row, ∀ j : Col,
    (rawAt r j = 21 ↔ r = hole j) ∧ rawAt r j ≤ 21 := by
  decide +kernel

theorem seed_zero : ∀ j : Col, seed (hole j) j = 0 := by decide +kernel
theorem seed_sum : ∀ j : Col, (∑ r : Row, seed r j) = 17 := by decide +kernel

-- Exact old difference lists: both old holes omitted, other residues counted
-- with multiplicities. Length 21, nodup and full residue membership give
-- the literal QDM condition, not merely a sum check.
def oldDifferences (i j : Col) : List C :=
  ((List.finRange 23).filter (fun r => decide (r ≠ hole i ∧ r ≠ hole j))).map
    (fun r => seed r j - seed r i)

theorem seed_diffs (i j : Col) (h : i ≠ j) :
    (oldDifferences i j).length = 21 ∧ (oldDifferences i j).Nodup ∧
    ∀ a : C, a ∈ oldDifferences i j := by
  have H : ∀ i j : Col, i ≠ j →
      (oldDifferences i j).length = 21 ∧ (oldDifferences i j).Nodup ∧
      ∀ a : C, a ∈ oldDifferences i j := by
    decide +kernel
  exact H i j h

end IARQDM22
