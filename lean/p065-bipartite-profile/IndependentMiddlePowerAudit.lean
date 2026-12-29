import ProfileMiddlePowerNative

namespace SparsePartition.RealPower
noncomputable section

private lemma ninth_fourth_identity (a : ℕ) :
    (((a:ℝ)^9)^(1/4:ℝ))=(a:ℝ)^(9/4:ℝ) := by
  rw [←Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ a) 9 (1/4)]
  congr 1
  norm_num

private lemma fourth_root_identity (a : ℕ) :
    (((a:ℝ)^4)^(1/4:ℝ))=(a:ℝ) := by
  rw [←Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ a) 4 (1/4)]
  norm_num

lemma middle_nine_four_upper {a b : ℕ} (h : a^9<b^4) :
    (a:ℝ)^(9/4:ℝ)<b := by
  have H := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ (a:ℝ)^9)
    (show (a:ℝ)^9<(b:ℝ)^4 by exact_mod_cast h) (by norm_num : 0<(1/4:ℝ))
  simpa only [ninth_fourth_identity,fourth_root_identity] using H

lemma middle_nine_four_lower {a b : ℕ} (h : b^4<a^9) :
    (b:ℝ)<(a:ℝ)^(9/4:ℝ) := by
  have H := Real.rpow_lt_rpow (by positivity : (0:ℝ) ≤ (b:ℝ)^4)
    (show (b:ℝ)^4<(a:ℝ)^9 by exact_mod_cast h) (by norm_num : 0<(1/4:ℝ))
  simpa only [ninth_fourth_identity,fourth_root_identity] using H

lemma middle_nine_four_equal {a b : ℕ} (h : a^9=b^4) :
    (a:ℝ)^(9/4:ℝ)=b := by
  have hR : (a:ℝ)^9=(b:ℝ)^4 := by exact_mod_cast h
  have H := congrArg (fun v:ℝ=>v^(1/4:ℝ)) hR
  simpa only [ninth_fourth_identity,fourth_root_identity] using H

/-- Exact p=9/4 control at h=16 via small integer fourth/ninth powers.
The first step is negative, and the second is positive. -/
theorem middle_interior_control :
    middleStep 16 (9/4) 0<0 ∧ 0<middleStep 16 (9/4) 1 := by
  have H0 := middle_nine_four_equal (a:=256) (b:=262144) (by norm_num)
  have H1 := middle_nine_four_upper (a:=31) (b:=2268) (by norm_num)
  have H2 := middle_nine_four_upper (a:=255) (b:=259846) (by norm_num)
  have H3 := middle_nine_four_lower (a:=60) (b:=10019) (by norm_num)
  have H4 := middle_nine_four_lower (a:=252) (b:=253017) (by norm_num)
  have e0 : middlePair 16 (9/4) 0=262144 := by
    norm_num [middlePair,F,g,Real.zero_rpow (by norm_num : (9/4:ℝ)≠0),H0]
  have e1 : middlePair 16 (9/4) 1=(31:ℝ)^(9/4:ℝ)+(255:ℝ)^(9/4:ℝ) := by
    norm_num [middlePair,F,g]
  have e2 : middlePair 16 (9/4) 2=(60:ℝ)^(9/4:ℝ)+(252:ℝ)^(9/4:ℝ) := by
    norm_num [middlePair,F,g]
  constructor
  · norm_num [middleStep]
    rw [e1,e0]
    linarith only [H1,H2]
  · norm_num [middleStep]
    rw [e2,e1]
    linarith only [H1,H2,H3,H4]

/-- The actual central complete graph K_{48,48}, balanced triples
of size 32, has the unique smaller normalized pair representative z=1 at p=9/4. -/
theorem middle_native_unique_interior {z : ℕ} (hz : z ≤ 8) :
    minimumValue (9/4) 3 32 48=some (middlePair 16 (9/4) z) ↔ z=1 := by
  have hp : (0:ℝ)<9/4 := by norm_num
  let i0 : Fin (16/2) := ⟨0,by decide⟩
  let i1 : Fin (16/2) := ⟨1,by decide⟩
  have H0 : middleStep 16 (9/4) i0<0 := middle_interior_control.1
  have H1 : 0<middleStep 16 (9/4) i1 := middle_interior_control.2
  have ht0 := ((middleThreshold_spec 16 i0).2.2.2.1 _ hp).mp H0.le
  have ht1 := ((middleThreshold_spec 16 i1).2.2.2.2 _ hp).mp H1.le
  have H := middle_center_minimum_iff (h:=16) (p:=9/4) (z:=z) (by omega) hp (by omega)
  change (minimumValue (9/4) 3 32 48=some (middlePair 16 (9/4) z) ↔ _) at H
  rw [H]
  constructor
  · intro ⟨hl,hr⟩
    by_contra! he
    by_cases hz0 : z=0
    · have H' := ((middleThreshold_spec 16 i0).2.2.2.2 _ hp).mpr
        (hr i0 (by change z ≤ 0; omega))
      exact (not_lt_of_ge H') H0
    · have H' := ((middleThreshold_spec 16 i1).2.2.2.1 _ hp).mpr
        (hl i1 (by change 1<z; omega))
      exact (not_lt_of_ge H') H1
  · intro he
    subst z
    constructor
    · intro j hj
      have hji : j ≤ i0 := by change j.val ≤ 0; omega
      exact ((middleThreshold_strictMono 16).monotone hji).trans ht0
    · intro j hj
      have hji : i1 ≤ j := hj
      exact ht1.trans ((middleThreshold_strictMono 16).monotone hji)

#print axioms middleLog_negative_propagates
#print axioms middleLog_high_negative
#print axioms middlePair_sign
#print axioms middleStep_positive_propagates
#print axioms middleStep_high_negative
#print axioms middle_ordered_increment
#print axioms middleStep_threshold
#print axioms middleThreshold_strictMono
#print axioms middle_threshold_two_slots
#print axioms middle_minimizers_unique_off_threshold
#print axioms middlePair_minimal_iff
#print axioms middle_center_candidates
#print axioms middle_center_minimum_iff
#print axioms middle_center_original_cost_iff
#print axioms middle_center_balanced
#print axioms middle_interior_control
#print axioms middle_native_unique_interior
#check middle_center_original_cost_iff
end
end SparsePartition.RealPower
