import IARQDM22CertA
import IARQDM22CertB
import IARQDM22CertC

set_option autoImplicit false
namespace IARQDM22

-- No symmetry restriction or unverified branch pruning: every possible
-- new hole (17 of 23 rows) is covered separately.
theorem all_blocks (x : Row) (hx : 6 ≤ x.val) : GoodBlock x := by
  have hbound := x.isLt
  have hb : x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 ∨ x.val = 16 ∨ x.val = 17 ∨ x.val = 18 ∨ x.val = 19 ∨ x.val = 20 ∨ x.val = 21 ∨ x.val = 22 := by omega
  rcases hb with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · have h : x = 6 := Fin.ext e
    rw [h]
    exact block6
  · have h : x = 7 := Fin.ext e
    rw [h]
    exact block7
  · have h : x = 8 := Fin.ext e
    rw [h]
    exact block8
  · have h : x = 9 := Fin.ext e
    rw [h]
    exact block9
  · have h : x = 10 := Fin.ext e
    rw [h]
    exact block10
  · have h : x = 11 := Fin.ext e
    rw [h]
    exact block11
  · have h : x = 12 := Fin.ext e
    rw [h]
    exact block12
  · have h : x = 13 := Fin.ext e
    rw [h]
    exact block13
  · have h : x = 14 := Fin.ext e
    rw [h]
    exact block14
  · have h : x = 15 := Fin.ext e
    rw [h]
    exact block15
  · have h : x = 16 := Fin.ext e
    rw [h]
    exact block16
  · have h : x = 17 := Fin.ext e
    rw [h]
    exact block17
  · have h : x = 18 := Fin.ext e
    rw [h]
    exact block18
  · have h : x = 19 := Fin.ext e
    rw [h]
    exact block19
  · have h : x = 20 := Fin.ext e
    rw [h]
    exact block20
  · have h : x = 21 := Fin.ext e
    rw [h]
    exact block21
  · have h : x = 22 := Fin.ext e
    rw [h]
    exact block22

-- Every candidate column with one hole and the original common-finite
-- difference permutation property fails. This is a particular six-column
-- QDM, not arbitrary five MOLS or arbitrary extensions of its development.
theorem fixed_seed_no_seventh_column (x : Row) (g : Row → C) :
    ¬ ValidColumn seed x g := by
  intro h
  have hx : 6 ≤ x.val := by
    by_contra hn
    let j : Col := ⟨x.val, Nat.lt_of_not_ge hn⟩
    have he : hole j = x := Fin.ext rfl
    exact h.1 j he.symm
  have hb := all_blocks x hx
  exact no_column_of_blocker seed x (witnessRows x)
    seed_sum seed_zero hb.1 hb.2.1 hb.2.2 g h

end IARQDM22
