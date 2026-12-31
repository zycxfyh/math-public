/- UNCOMPILED: finite near-saturated row consequence, not a global lift. -/
import PC3531AxisSaturation

namespace PC3531
open scoped BigOperators

-- Count actual integer steps, not only their residues.
theorem sum_unit_steps_defects {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ℤ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∑ i ∈ s, f i) = (s.card : ℤ) - 2 * ((s.filter (fun i => f i = -1)).card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hrest : ∀ j ∈ s, f j = 1 ∨ f j = -1 :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hs := ih hrest
    rcases hf i (Finset.mem_insert_self i s) with h | h
    · simp [Finset.sum_insert, hi, h, hs, Finset.filter_insert] <;> omega
    · have hn : i ∉ s.filter (fun j => f j = -1) :=
        fun hm => hi (Finset.mem_filter.mp hm).1
      simp [Finset.sum_insert, hi, h, hs, Finset.filter_insert, hn] <;> omega

theorem exactly_one_negative {L : ℕ} (δ : Fin L → ℤ)
    (hunit : ∀ j, δ j = 1 ∨ δ j = -1)
    (hw : (∑ j : Fin L, δ j) = (L:ℤ)-2) :
    ∃ a : Fin L, ∀ j : Fin L, δ j = -1 ↔ j = a := by
  have h := sum_unit_steps_defects Finset.univ δ (fun i _ => hunit i)
  have hc : ((Finset.univ : Finset (Fin L)).filter (fun j => δ j = -1)).card = 1 := by
    rw [hw] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  refine ⟨a, fun j => ?_⟩
  have hj : j ∈ (Finset.univ : Finset (Fin L)).filter (fun j => δ j = -1) ↔ j = a := by
    rw [ha, Finset.mem_singleton]
  simpa using hj

-- Formula along one unwrapped row. A defect at a affects vertices j>a.
def defectTerm (a j : ℕ) : Color := if a<j then 2 else 0

def defectRow (a j : ℕ) (c : Color) : Color :=
  c + (j:Color) - defectTerm a j

theorem defectRow_step (a j : ℕ) (c : Color) :
    defectRow a (j+1) c =
      defectRow a j c + ((if j=a then (-1:ℤ) else 1):Color) := by
  by_cases h : j=a
  · subst j
    have h' : a<a+1 := by omega
    simp [defectRow, defectTerm, h', Nat.cast_add] <;> ring
  · by_cases h1 : a<j
    · have h2 : a<j+1 := by omega
      simp [defectRow, defectTerm, h1,h2,h,Nat.cast_add] <;> ring
    · have h2 : ¬a<j+1 := by omega
      simp [defectRow, defectTerm, h1,h2,h,Nat.cast_add] <;> ring

theorem defectRow_wrap_iff {L a : ℕ} (ha : a<L) (c : Color) :
    defectRow a L c = c ↔ (L:Color)=2 := by
  simp only [defectRow, defectTerm, if_pos ha, sub_eq_iff_eq_add]
  constructor
  · intro h; exact add_left_cancel h
  · intro h; rw [h]

-- Exact reconstruction on the finite segment, including the wrap vertex L.
theorem defectRow_reconstruction {L : ℕ} (δ : Fin L → ℤ)
    (c : ℕ → Color)
    (hunit : ∀ j, δ j=1 ∨ δ j= -1)
    (hstep : ∀ j : Fin L, c (j.val+1)=c j.val+(δ j:Color))
    (hw : (∑ j : Fin L, δ j) = (L:ℤ)-2) :
    ∃ a : Fin L, (∀ j : Fin L, δ j= -1 ↔ j=a) ∧
      (∀ j≤L, c j=defectRow a.val j (c 0)) := by
  obtain ⟨a, ha⟩ := exactly_one_negative δ hunit hw
  refine ⟨a, ha, ?_⟩
  intro j
  induction j with
  | zero => intro _; simp [defectRow,defectTerm]
  | succ j ih =>
    intro hj
    have hj' : j<L := by omega
    let i : Fin L := ⟨j,hj'⟩
    have hi : δ i = (if j=a.val then (-1:ℤ) else 1) := by
      by_cases he : j=a.val
      · have hie : i=a := Fin.ext he
        simp [he,(ha i).2 hie]
      · rcases hunit i with h | h
        · simp [he,h]
        · exact False.elim (he (congrArg Fin.val ((ha i).1 h)))
    have hs := hstep i
    change c (j+1)=c j+(δ i:Color) at hs
    rw [hs, ih (by omega), hi, defectRow_step]
    by_cases he : j=a.val <;> simp [he]

end PC3531
