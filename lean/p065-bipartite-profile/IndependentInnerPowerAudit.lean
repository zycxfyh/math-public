import ProfileInnerPowerNative
import IndependentMiddlePowerAudit

namespace SparsePartition.RealPower
noncomputable section

/-- Exact new odd-centre control. Existing proven fourth-root order
lemmas are reused, on ten new concrete integer inequalities. -/
theorem inner_odd_interior_control :
    innerStep 17 8 (9/4) 2<0 ∧ 0< innerStep 17 8 (9/4) 3 := by
  have l30 := middle_nine_four_lower (a:=30) (b:=2106) (by norm_num)
  have u30 := middle_nine_four_upper (a:=30) (b:=2107) (by norm_num)
  have l66 := middle_nine_four_lower (a:=66) (b:=12415) (by norm_num)
  have u66 := middle_nine_four_upper (a:=66) (b:=12416) (by norm_num)
  have l42 := middle_nine_four_lower (a:=42) (b:=4490) (by norm_num)
  have u42 := middle_nine_four_upper (a:=42) (b:=4491) (by norm_num)
  have l60 := middle_nine_four_lower (a:=60) (b:=10019) (by norm_num)
  have u60 := middle_nine_four_upper (a:=60) (b:=10020) (by norm_num)
  have l52 := middle_nine_four_lower (a:=52) (b:=7261) (by norm_num)
  have u52 := middle_nine_four_upper (a:=52) (b:=7262) (by norm_num)
  have e2 : innerPair 17 8 (9/4) 2=(30:ℝ)^(9/4:ℝ)+(66:ℝ)^(9/4:ℝ) := by
    norm_num [innerPair,F,g]
  have e3 : innerPair 17 8 (9/4) 3=(42:ℝ)^(9/4:ℝ)+(60:ℝ)^(9/4:ℝ) := by
    norm_num [innerPair,F,g]
  have e4 : innerPair 17 8 (9/4) 4=(52:ℝ)^(9/4:ℝ)+(52:ℝ)^(9/4:ℝ) := by
    norm_num [innerPair,F,g]
  constructor
  · norm_num [innerStep]
    rw [e3,e2]
    linarith only [l30,l66,u42,u60]
  · norm_num [innerStep]
    rw [e4,e3]
    linarith only [l52,u42,u60]

theorem inner_odd_native_unique_interior {z : ℕ} (hz : z≤4) :
    minimumValue (9/4) 3 17 25=some (innerPair 17 8 (9/4) z) ↔ z=3 := by
  have hm : (2*8:ℕ)≤17 := by decide
  have hp : (0:ℝ)<9/4 := by norm_num
  let i2 : Fin (8/2) := ⟨2,by decide⟩
  let i3 : Fin (8/2) := ⟨3,by decide⟩
  have H2 : innerStep 17 8 (9/4) i2<0 := inner_odd_interior_control.1
  have H3 : 0< innerStep 17 8 (9/4) i3 := inner_odd_interior_control.2
  have ht2 := ((innerThreshold_spec 17 8 hm i2).2.2.2.1 _ hp).mp H2.le
  have ht3 := ((innerThreshold_spec 17 8 hm i3).2.2.2.2 _ hp).mp H3.le
  have H := inner_minimum_iff (m:=17) (b:=8) (p:=9/4) (z:=z)
    (by decide) hm (by norm_num) (by exact hz)
  change (minimumValue (9/4) 3 17 25=some (innerPair 17 8 (9/4) z) ↔ _) at H
  rw [H]
  constructor
  · intro ⟨hl,hr⟩
    by_contra! he
    by_cases h : z≤2
    · have H' := ((innerThreshold_spec 17 8 hm i2).2.2.2.2 _ hp).mpr
        (hr i2 (by change z≤2; omega))
      exact (not_lt_of_ge H') H2
    · have H' := ((innerThreshold_spec 17 8 hm i3).2.2.2.1 _ hp).mpr
        (hl i3 (by change 3< z; omega))
      exact (not_lt_of_ge H') H3
  · intro he
    subst z
    constructor
    · intro j hj
      exact ((innerThreshold_strictMono 17 8 hm).monotone (show j≤ i2 from by
        change j.val≤2
        omega)).trans ht2
    · intro j hj
      exact ht3.trans ((innerThreshold_strictMono 17 8 hm).monotone (show i3≤ j from hj))

theorem reject_odd_pure_17 :
    minimumValue (9/4) 3 17 25≠some (innerPair 17 8 (9/4) 0) := by
  intro H
  have he := (inner_odd_native_unique_interior (z:=0) (by decide)).mp (by simpa using H)
  omega

theorem reject_odd_balanced_17 :
    minimumValue (9/4) 3 17 25≠some (innerPair 17 8 (9/4) 4) := by
  intro H
  have he := (inner_odd_native_unique_interior (z:=4) (by decide)).mp (by simpa using H)
  omega

/-- Adverse example for a naive transfer of the even p=2 pure minimum. -/
theorem inner_odd_p2_control :
    innerPair 9 4 2 0=400 ∧ innerPair 9 4 2 1=388 ∧ innerPair 9 4 2 2=392 := by
  norm_num [innerPair,F,g,Real.rpow_two]

theorem inner_odd_native_p2 : minimumValue 2 3 9 13=some 388 := by
  have hm : (2*4:ℕ)≤9 := by decide
  have H : ∀ y : ℕ, y≤4/2 → innerPair 9 4 2 1≤ innerPair 9 4 2 y := by
    intro y hy
    have he : y=0∨y=1∨y=2 := by omega
    rcases he with rfl|rfl|rfl <;> norm_num [innerPair,F,g,Real.rpow_two]
  have ht := (innerPair_minimal_iff hm (p:=2) (z:=1) (by norm_num) (by decide)).mp (by simpa using H)
  have he := (inner_minimum_iff (m:=9) (b:=4) (p:=2) (z:=1)
    (by decide) hm (by norm_num) (by decide)).mpr ht
  norm_num [innerPair,F,g,Real.rpow_two] at he
  exact he

theorem reject_odd_pure_p2 : minimumValue 2 3 9 13≠some 400 := by
  rw [inner_odd_native_p2]
  norm_num

theorem reject_odd_balanced_p2 : minimumValue 2 3 9 13≠some 392 := by
  rw [inner_odd_native_p2]
  norm_num

theorem inner_nondegenerate_pure_control : minimumValue (3/2) 3 17 17=some 0 :=
  inner_pure_minimum (by decide) (by norm_num)

#print axioms innerCurveRatio_strict
#print axioms innerLogHD_eq
#print axioms innerLogHD_deriv
#print axioms innerLog_negative_propagates
#print axioms innerLog_high_negative
#print axioms innerPair_sign
#print axioms innerStep_positive_propagates
#print axioms innerStep_high_negative
#print axioms innerStep_two_sign
#print axioms innerStep_threshold
#print axioms innerThreshold_strictMono
#print axioms innerPair_minimal_iff
#print axioms inner_threshold_two_slots
#print axioms inner_minimizers_unique_off_threshold
#print axioms inner_balanced_minimal
#print axioms inner_odd_first_threshold
#print axioms inner_odd_later_threshold
#print axioms inner_pair_candidate
#print axioms inner_candidate_dominated
#print axioms inner_minimum_iff
#print axioms inner_original_cost_iff
#print axioms inner_minimum_balanced
#print axioms inner_pure_minimum
#print axioms inner_odd_interior_control
#print axioms inner_odd_native_unique_interior
#print axioms reject_odd_pure_17
#print axioms reject_odd_balanced_17
#print axioms inner_odd_p2_control
#print axioms inner_odd_native_p2
#print axioms reject_odd_pure_p2
#print axioms reject_odd_balanced_p2
#print axioms inner_nondegenerate_pure_control
#check inner_original_cost_iff
end
end SparsePartition.RealPower
