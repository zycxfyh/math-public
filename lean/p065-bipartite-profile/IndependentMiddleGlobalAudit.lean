import ProfileMiddleGlobalNative
namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

theorem inter_positive_even140 {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 140 = some c ∧ minimumValue p 3 140 210 = some c := by
  obtain ⟨c,h,hmax,_⟩ := inter_global_center (m:=140) (by norm_num [interLarge]) hp hp3
  exact ⟨c,hmax,by simpa using h⟩

theorem inter_positive_odd4001 {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 4001 = some c ∧ minimumValue p 3 4001 6001 = some c ∧
      minimumValue p 3 4001 6002 = some c := by
  obtain ⟨c,h,hmax,H⟩ := inter_global_center (m:=4001) (by norm_num [interLarge]) hp hp3
  exact ⟨c,hmax,by simpa using h,(H 6002 (by omega)).mpr (Or.inr (by norm_num))⟩

theorem inter_reject_outer140 {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 140 = some c) : minimumValue p 3 140 71 ≠ some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center (m:=140) (by norm_num [interLarge]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro h
  have hh := (H 71 (by omega)).mp h
  omega

theorem inter_reject_inner4001 {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 4001 = some c) : minimumValue p 3 4001 6000 ≠ some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center (m:=4001) (by norm_num [interLarge]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro h
  have hh := (H 6000 (by omega)).mp h
  omega

theorem inter_guard_reject_odd139 : ¬ interLarge 139 := by norm_num [interLarge]
theorem inter_guard_reject_odd3999 : ¬ interLarge 3999 := by norm_num [interLarge]

#print axioms interBase_bounds
#print axioms interF_mono
#print axioms interF_symmetry
#print axioms interF_antitone_exponent
#print axioms interPair_antitone_exponent
#print axioms interCut_antitone
#print axioms interPair_scale
#print axioms interPair_after_increasing
#print axioms interPair_high_lower
#print axioms interPowUpper
#print axioms interPowLower
#print axioms interPowStrictUpper
#print axioms interSlab_lower
#print axioms interCut_relative
#print axioms inter_pair_deriv_positive
#print axioms inter_pair_low_slabs
#print axioms inter_pair_low
#print axioms inter_cut_low
#print axioms inter_pair_middle
#print axioms inter_cut_middle
#print axioms inter_high_cut_exists
#print axioms inter_uniform_gap
#print axioms interBase_deriv
#print axioms interF_deriv
#print axioms interD_deriv
#print axioms interDD_upper
#print axioms interD_continuous
#print axioms interD_increment
#print axioms interF_tangent_upper
#print axioms interRoundCost_upper
#print axioms interF_lipschitz_upper
#print axioms interScale_pos
#print axioms interF_scale
#print axioms inter_low_pair_row
#print axioms inter_trim_pair
#print axioms inter_central_pair_minimum
#print axioms inter_pair_gap
#print axioms inter_minimum_exists
#print axioms inter_minimum_complement
#print axioms inter_outer_cap
#print axioms inter_error_small
#print axioms inter_global_center
#print axioms inter_global_extremizer_iff
#print axioms inter_positive_even140
#print axioms inter_positive_odd4001
#print axioms inter_reject_outer140
#print axioms inter_reject_inner4001
#print axioms inter_guard_reject_odd139
#print axioms inter_guard_reject_odd3999
#check inter_global_extremizer_iff
end
end SparsePartition.RealPower
