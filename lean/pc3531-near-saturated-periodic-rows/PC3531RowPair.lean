/- UNCOMPILED: exact two-row compatibility for given near-saturated rows. -/
import PC3531RowDefect

namespace PC3531

-- Vertical difference at j, y+1 minus y, in ZMod 3.
def pairDiff (a b j : ℕ) (d : Color) : Color :=
  d + defectTerm a j - defectTerm b j

theorem row_diff_eq (a b j : ℕ) (cA cB : Color) :
    defectRow b j cB - defectRow a j cA = pairDiff a b j (cB-cA) := by
  unfold defectRow pairDiff
  ring

-- d is a proper vertical step at the base vertex. If a=b both choices work.
theorem pair_compatible {L : ℕ} (a b : Fin L) (d : Color)
    (hd : d=1 ∨ d= -1) :
    (∀ j : Fin L, pairDiff a.val b.val j.val d ≠ 0) ↔
      ((a.val<b.val → d= -1) ∧ (b.val<a.val → d=1)) := by
  constructor
  · intro hp
    constructor
    · intro hab
      rcases hd with h|h
      · have hz : pairDiff a.val b.val b.val d = 0 := by
          simp [pairDiff,defectTerm,h,hab] <;> decide
        exact False.elim (hp b hz)
      · exact h
    · intro hba
      rcases hd with h|h
      · exact h
      · have hz : pairDiff a.val b.val a.val d = 0 := by
          simp [pairDiff,defectTerm,h,hba] <;> decide
        exact False.elim (hp a hz)
  · rintro ⟨hab,hba⟩ j
    by_cases ha : a.val<j.val <;> by_cases hb : b.val<j.val
    · rcases hd with h|h <;> simp [pairDiff,defectTerm,ha,hb,h] <;> decide
    · have h := hab (by omega)
      simp only [pairDiff,defectTerm,if_pos ha,if_neg hb,h]
      decide
    · have h := hba (by omega)
      simp only [pairDiff,defectTerm,if_neg ha,if_pos hb,h]
      decide
    · rcases hd with h|h <;> simp [pairDiff,defectTerm,ha,hb,h] <;> decide

theorem proper_rows_iff {L : ℕ} (a b : Fin L) (cA cB : Color)
    (hd : cB-cA=1 ∨ cB-cA= -1) :
    (∀ j : Fin L, defectRow a.val j.val cA ≠ defectRow b.val j.val cB) ↔
      ((a.val<b.val → cB-cA= -1) ∧ (b.val<a.val → cB-cA=1)) := by
  rw [← pair_compatible a b (cB-cA) hd]
  constructor
  · intro h j hz
    apply h j
    rw [← row_diff_eq] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro h j he
    apply h j
    rw [← row_diff_eq, he, sub_self]

end PC3531
