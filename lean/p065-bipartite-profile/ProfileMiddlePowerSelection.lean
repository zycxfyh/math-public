import ProfileMiddlePowerThreshold

namespace SparsePartition.RealPower
noncomputable section

private lemma middle_chain {f : ℕ→ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i,a ≤ i → i < b → f i ≤ f (i+1)) : f a ≤ f b := by
  induction b generalizing a with
  | zero =>
    have ha : a=0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases hEq : a=b+1
    · rw [hEq]
    · have ha : a ≤ b := by omega
      exact (ih ha (fun i hi hj=>hstep i hi (by omega))).trans (hstep b ha (by omega))

def middleThresholdCondition (h : ℕ) (p : ℝ) (z : ℕ) : Prop :=
  (∀ i : Fin (h/2), i.val < z → middleThreshold h i ≤ p) ∧
  (∀ i : Fin (h/2), z ≤ i.val → p ≤ middleThreshold h i)

/-- Exact finite staircase: all smaller pair minimizers are exactly
the slots between successive true exponent thresholds. -/
theorem middlePair_minimal_iff {h z : ℕ} {p : ℝ} (hp : 0 < p) (hz : z ≤ h/2) :
    (∀ y ≤ h/2, middlePair h p z ≤ middlePair h p y) ↔
    middleThresholdCondition h p z := by
  constructor
  · intro hmin
    constructor
    · intro i hi
      let j : Fin (h/2) := ⟨z-1,by omega⟩
      have hj : middlePair h p z ≤ middlePair h p (z-1:ℕ) :=
        hmin _ (by omega)
      have hcast : ((z-1:ℕ):ℝ)+1=z := by
        exact_mod_cast (show z-1+1=z by omega)
      have he : middleStep h p j ≤ 0 := by
        change middlePair h p (((z-1:ℕ):ℝ)+1)-middlePair h p (z-1:ℕ) ≤ 0
        rw [hcast]
        linarith only [hj]
      have ht := ((middleThreshold_spec h j).2.2.2.1 p hp).mp he
      exact ((middleThreshold_strictMono h).monotone (show i ≤ j from by
        change i.val ≤ z-1; omega)).trans ht
    · intro i hi
      let j : Fin (h/2) := ⟨z,by omega⟩
      have hj := hmin (z+1) (by omega)
      have he : 0 ≤ middleStep h p j := by
        change 0 ≤ middlePair h p ((z:ℝ)+1)-middlePair h p z
        rw [← Nat.cast_succ]
        linarith only [hj]
      have ht := ((middleThreshold_spec h j).2.2.2.2 p hp).mp he
      exact ht.trans ((middleThreshold_strictMono h).monotone (show j ≤ i from hi))
  · intro ⟨hl,hr⟩ y hy
    by_cases hleft : y ≤ z
    · have H : -(middlePair h p (y:ℝ)) ≤  -(middlePair h p (z:ℝ)) := by
        apply middle_chain (f:=fun i=> -middlePair h p (i:ℝ)) hleft
        intro i _ hi
        let j : Fin (h/2) := ⟨i,by omega⟩
        have hstep := ((middleThreshold_spec h j).2.2.2.1 p hp).mpr (hl j hi)
        change middlePair h p ((i:ℝ)+1)-middlePair h p i ≤ 0 at hstep
        push_cast
        linarith only [hstep]
      linarith only [H]
    · apply middle_chain (f:=fun i=>middlePair h p (i:ℝ)) (show z ≤ y by omega)
      intro i hi hj
      let j : Fin (h/2) := ⟨i,by omega⟩
      have hstep := ((middleThreshold_spec h j).2.2.2.2 p hp).mpr (hr j hi)
      change 0 ≤ middlePair h p ((i:ℝ)+1)-middlePair h p i at hstep
      push_cast
      linarith only [hstep]

/-- Every p >= 5/2 selects the balanced end, including h=1 (no steps). -/
theorem middle_balanced_minimal {h : ℕ} {p : ℝ} (hp : 5/2 ≤ p) :
    ∀ y ≤ h/2, middlePair h p (h/2:ℕ) ≤ middlePair h p y := by
  apply (middlePair_minimal_iff (by linarith : 0 < p) (le_refl (h/2))).mpr
  constructor
  · intro i hi
    exact (middleThreshold_spec h i).2.1.le.trans hp
  · intro i hi
    exfalso
    exact (not_le_of_gt i.isLt) hi

/-- At the z-th threshold there are exactly two smaller pair
minimizers, namely z and z+1. -/
theorem middle_threshold_two_slots (h : ℕ) (i : Fin (h/2)) {z : ℕ}
    (hz : z ≤ h/2) :
    middleThresholdCondition h (middleThreshold h i) z ↔
      z=i.val ∨ z=i.val+1 := by
  constructor
  · intro ⟨hl,hr⟩
    by_contra! hn
    have H : z < i.val ∨ i.val+1 < z := by omega
    rcases H with H|H
    · let j : Fin (h/2) := ⟨z,by omega⟩
      exact (not_lt_of_ge (hr j le_rfl))
        (middleThreshold_strictMono h (show j < i from H))
    · let j : Fin (h/2) := ⟨i.val+1,by omega⟩
      exact (not_lt_of_ge (hl j H))
        (middleThreshold_strictMono h (show i < j by change i.val < i.val+1; omega))
  · rintro (rfl|rfl)
    · exact ⟨fun j hj=>(middleThreshold_strictMono h).monotone (show j ≤ i by
          change j.val ≤ i.val; omega),
        fun j hj=>(middleThreshold_strictMono h).monotone (show i ≤ j from hj)⟩
    · exact ⟨fun j hj=>(middleThreshold_strictMono h).monotone (show j ≤ i by
          change j.val ≤ i.val; omega),
        fun j hj=>(middleThreshold_strictMono h).monotone (show i ≤ j by
          change i.val ≤ j.val; omega)⟩

theorem middle_minimizers_unique_off_threshold {h z w : ℕ} {p : ℝ}
    (hp : 0 < p) (hz : z ≤ h/2) (hw : w ≤ h/2)
    (hnot : ∀ i : Fin (h/2), middleThreshold h i≠p)
    (hZ : middleThresholdCondition h p z) (hW : middleThresholdCondition h p w) :
    z=w := by
  by_contra! he
  rcases lt_or_gt_of_ne he with hzw|hwz
  · let i : Fin (h/2) := ⟨z,by omega⟩
    exact hnot i (le_antisymm (hW.1 i hzw) (hZ.2 i le_rfl))
  · let i : Fin (h/2) := ⟨w,by omega⟩
    exact hnot i (le_antisymm (hZ.1 i hwz) (hW.2 i le_rfl))

#print axioms middle_threshold_two_slots
#print axioms middle_minimizers_unique_off_threshold
#print axioms middlePair_minimal_iff
#print axioms middle_balanced_minimal
end
end SparsePartition.RealPower
