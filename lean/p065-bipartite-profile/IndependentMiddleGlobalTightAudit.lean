import ProfileMiddleGlobalTightNative
namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

theorem tighter_basic_even_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 74=some c ∧ minimumValue p 3 74 111=some c := by
  obtain ⟨c,h,hmax,_⟩ := inter_global_center_74_1205 (m:=74)
    (by norm_num [interGate74]) hp hp3
  exact ⟨c,hmax,by simpa using h⟩

theorem tighter_basic_odd_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 1205=some c ∧ minimumValue p 3 1205 1807=some c ∧
      minimumValue p 3 1205 1808=some c := by
  obtain ⟨c,h,hmax,H⟩ := inter_global_center_74_1205 (m:=1205)
    (by norm_num [interGate74]) hp hp3
  exact ⟨c,hmax,by simpa using h,(H 1808 (by omega)).mpr (Or.inr (by norm_num))⟩

theorem tighter_basic_outer_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 74=some c) : minimumValue p 3 74 38≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_74_1205 (m:=74) (by norm_num [interGate74]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 38 (by omega)).mp H'
  omega

theorem tighter_basic_inner_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 1205=some c) : minimumValue p 3 1205 1806≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_74_1205 (m:=1205) (by norm_num [interGate74]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 1806 (by omega)).mp H'
  omega

-- Negative guards are not claimed to be counterexamples below the threshold.
theorem tighter_basic_even_guard_negative : ¬ interGate74 72 := by norm_num [interGate74]
theorem tighter_basic_odd_guard_negative : ¬ interGate74 1203 := by norm_num [interGate74]

#print axioms interD_tighter
#print axioms interDD_local_tighter
#print axioms interD_lipschitz_tighter
#print axioms interD_increment_tighter
#print axioms interF_tangent_local_tighter
#print axioms interRoundCost_local_upper
#print axioms inter_rounded_low_witness
#print axioms inter_trim_low_witness
#print axioms inter_outer_cap_tighter
#print axioms inter_pair_gap_tighter
#print axioms inter_error_tighter_of
#print axioms inter_global_center_guarded
#print axioms inter_global_extremizer_guarded
#print axioms inter_gate74_error
#print axioms inter_global_center_74_1205
#print axioms inter_global_extremizer_74_1205
#print axioms tighter_basic_even_positive
#print axioms tighter_basic_odd_positive
#print axioms tighter_basic_outer_negative
#print axioms tighter_basic_inner_negative
#print axioms tighter_basic_even_guard_negative
#print axioms tighter_basic_odd_guard_negative
#check inter_global_extremizer_74_1205
end
end SparsePartition.RealPower
