import ProfileMiddleGlobalSharpNative
namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

theorem tighter_sharp_even_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 60=some c ∧ minimumValue p 3 60 90=some c := by
  obtain ⟨c,h,hmax,_⟩ := inter_global_center_60_805 (m:=60)
    (by norm_num [interGate60]) hp hp3
  exact ⟨c,hmax,by simpa using h⟩

theorem tighter_sharp_odd_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 805=some c ∧ minimumValue p 3 805 1207=some c ∧
      minimumValue p 3 805 1208=some c := by
  obtain ⟨c,h,hmax,H⟩ := inter_global_center_60_805 (m:=805)
    (by norm_num [interGate60]) hp hp3
  exact ⟨c,hmax,by simpa using h,(H 1208 (by omega)).mpr (Or.inr (by norm_num))⟩

theorem tighter_sharp_outer_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 60=some c) : minimumValue p 3 60 31≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_60_805 (m:=60) (by norm_num [interGate60]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 31 (by omega)).mp H'
  omega

theorem tighter_sharp_inner_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 805=some c) : minimumValue p 3 805 1206≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_60_805 (m:=805) (by norm_num [interGate60]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 1206 (by omega)).mp H'
  omega

-- Negative guards are not claimed to be counterexamples below the threshold.
theorem tighter_sharp_even_guard_negative : ¬ interGate60 58 := by norm_num [interGate60]
theorem tighter_sharp_odd_guard_negative : ¬ interGate60 803 := by norm_num [interGate60]

#print axioms interAlpha_wide
#print axioms interPhaseRatio_pos
#print axioms interPhaseLog_eq
#print axioms interPhaseLog_deriv
#print axioms interPhaseLogD_anti
#print axioms interPhaseLog_slope_anti
#print axioms interPhaseIndex_mono
#print axioms interPhaseIndex_exp
#print axioms interCross_range
#print axioms interCross_alpha_pow
#print axioms interCross_exact
#print axioms interCross_minimax
#print axioms interCross_three_cap
#print axioms inter_high_gap_tighter
#print axioms interBernoulli_ninefourth
#print axioms inter_pair_low_tighter
#print axioms inter_uniform_gap_tighter
#print axioms inter_gate60_error
#print axioms inter_global_center_60_805
#print axioms inter_global_extremizer_60_805
#print axioms tighter_sharp_even_positive
#print axioms tighter_sharp_odd_positive
#print axioms tighter_sharp_outer_negative
#print axioms tighter_sharp_inner_negative
#print axioms tighter_sharp_even_guard_negative
#print axioms tighter_sharp_odd_guard_negative
#check inter_global_extremizer_60_805
end
end SparsePartition.RealPower
