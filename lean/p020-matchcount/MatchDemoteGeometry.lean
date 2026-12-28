import MatchFullBlock

namespace MatchingCount.DemoteGeometry

def demote (a t v : Nat) : Nat :=
  if v = a then t else if a < v ∧ v ≤ t then v - 1 else v

def undo (a t v : Nat) : Nat :=
  if v = t then a else if a ≤ v ∧ v < t then v + 1 else v

theorem demote_bound {a t n v : Nat} (hat : a ≤ t) (ht : t < n)
    (hv : v < n) : demote a t v < n := by
  unfold demote
  split <;> try omega
  split <;> omega

theorem undo_bound {a t n v : Nat} (hat : a ≤ t) (ht : t < n)
    (hv : v < n) : undo a t v < n := by
  unfold undo
  split <;> try omega
  split <;> omega

theorem undo_demote {a t v : Nat} (hat : a ≤ t) :
    undo a t (demote a t v) = v := by
  unfold demote undo
  split
  · split <;> omega
  · repeat' first | split | omega

theorem demote_undo {a t v : Nat} (hat : a ≤ t) :
    demote a t (undo a t v) = v := by
  unfold undo demote
  split
  · split <;> omega
  · repeat' first | split | omega

def demoteEquiv {n : Nat} (a t : Nat) (hat : a ≤ t) (ht : t < n) :
    Fin n ≃ Fin n where
  toFun v := ⟨demote a t v.val, demote_bound hat ht v.isLt⟩
  invFun v := ⟨undo a t v.val, undo_bound hat ht v.isLt⟩
  left_inv v := Fin.ext (undo_demote (v := v.val) hat)
  right_inv v := Fin.ext (demote_undo (v := v.val) hat)

theorem prefix_fixed {a t v : Nat} (hat : a ≤ t) :
    demote a t v < t + 1 ↔ v < t + 1 := by
  unfold demote
  split <;> try omega
  split <;> omega

theorem comparison_fixed_away {a t v w : Nat} (hat : a ≤ t)
    (hv : v ≠ a) (hw : w ≠ a) :
    demote a t v < demote a t w ↔ v < w := by
  unfold demote
  simp only [hv, hw, if_false]
  split <;> split <;> omega

theorem comparison_fixed_left {a t w : Nat} (hat : a ≤ t)
    (hw : ¬ (a < w ∧ w ≤ t)) :
    demote a t a < demote a t w ↔ a < w := by
  by_cases h : w = a
  · subst w
    simp
  · simp [demote, h, hw]
    omega

theorem comparison_fixed_right {a t v : Nat} (hat : a ≤ t)
    (hv : ¬ (a < v ∧ v ≤ t)) :
    demote a t v < demote a t a ↔ v < a := by
  by_cases h : v = a
  · subst v
    simp
  · simp [demote, h, hv]
    omega

theorem comparison_fixed {a t v w : Nat} (hat : a ≤ t)
    (hleft : v = a → ¬ (a < w ∧ w ≤ t))
    (hright : w = a → ¬ (a < v ∧ v ≤ t)) :
    demote a t v < demote a t w ↔ v < w := by
  by_cases hv : v = a
  · subst v
    exact comparison_fixed_left hat (hleft rfl)
  · by_cases hw : w = a
    · subst w
      exact comparison_fixed_right hat (hright rfl)
    · exact comparison_fixed_away hat hv hw

variable {K : Type*} {n : Nat}

/-- A path-determined rank permutation; q only appears in proof-level construction. -/
def demoteOrder (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val ≤ t.val) : K ≃ Fin n :=
  q.trans (demoteEquiv (q x).val t.val hxt t.isLt)

theorem demoteOrder_val (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val ≤ t.val) (y : K) :
    (demoteOrder q x t hxt y).val =
      demote (q x).val t.val (q y).val := rfl

theorem demoteOrder_target (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val ≤ t.val) : demoteOrder q x t hxt x = t := by
  apply Fin.ext
  rw [demoteOrder_val]
  simp [demote]

theorem demoteOrder_prefix (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val ≤ t.val) :
    {y : K | (demoteOrder q x t hxt y).val < t.val + 1} =
      {y : K | (q y).val < t.val + 1} := by
  ext y
  simp only [Set.mem_setOf_eq, demoteOrder_val]
  exact prefix_fixed hxt

theorem demoteOrder_changes_target (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val < t.val) :
    (demoteOrder q x t (Nat.le_of_lt hxt)).symm t ≠ q.symm t := by
  intro H
  have newTarget : (demoteOrder q x t (Nat.le_of_lt hxt)).symm t = x := by
    apply (demoteOrder q x t (Nat.le_of_lt hxt)).injective
    rw [Equiv.apply_symm_apply, demoteOrder_target]
  have hx : q x = t := by
    rw [← newTarget, H, Equiv.apply_symm_apply]
  rw [hx] at hxt
  omega

/-- Every comparison in the stored transcript has the same strict answer.
The two conditions concern only queries involving x. They are checked using
the actual adjacent-block geometry in the downstream module. -/
theorem demoteOrder_trace (q : K ≃ Fin n) (x : K) (t : Fin n)
    (hxt : (q x).val ≤ t.val) (T : List (K × K))
    (safe : ∀ c ∈ T,
      (c.1 = x → ¬ ((q x).val < (q c.2).val ∧ (q c.2).val ≤ t.val)) ∧
      (c.2 = x → ¬ ((q x).val < (q c.1).val ∧ (q c.1).val ≤ t.val))) :
    ∀ c ∈ T,
      (demoteOrder q x t hxt c.1 < demoteOrder q x t hxt c.2) ↔
        q c.1 < q c.2 := by
  intro c hc
  change (demoteOrder q x t hxt c.1).val <
    (demoteOrder q x t hxt c.2).val ↔ (q c.1).val < (q c.2).val
  rw [demoteOrder_val, demoteOrder_val]
  apply comparison_fixed hxt
  · intro he
    exact (safe c hc).1 (q.injective (Fin.ext he))
  · intro he
    exact (safe c hc).2 (q.injective (Fin.ext he))

end MatchingCount.DemoteGeometry
