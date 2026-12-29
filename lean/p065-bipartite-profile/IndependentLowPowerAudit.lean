import ProfileLowPowerNative

namespace SparsePartition.RealPower
noncomputable section

theorem auditLowPowerEven : maximumValue 1 3 14=some 49 := by
  have h := lowPower_even_global (p:=1) (m:=14) (by norm_num) (by norm_num) (by omega) (by omega)
  norm_num [F,g,Real.rpow_one] at h
  exact h

theorem auditLowPowerOddGateLinear : maximumValue 1 3 139=some 4830 := by
  have h := lowPower_odd_large_global (h:=69) (p:=1) (by omega) (by norm_num) (by norm_num)
  norm_num [lowPowerCenter,F,g,Real.rpow_one] at h
  exact h

theorem auditLowPowerOddGateSquare : maximumValue 2 3 139=some 23328628 := by
  have h := lowPower_odd_large_global (h:=69) (p:=2) (by omega) (by norm_num) (by norm_num)
  norm_num [lowPowerCenter,F,g,Real.rpow_two] at h
  exact h

theorem auditLowPowerOddSmallAdverse : maximumValue 2 3 5 ≠ some (lowPowerCenter 2 5) := by
  have h := lowPower_odd_small_global (h:=2) (p:=2) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [show 2*(2:ℕ)+1=5 by decide] at h
  rw [h]
  norm_num [lowPowerCenter,lowPowerMass,F,g,Real.rpow_two]

theorem auditLowPowerHighExponentAdverse : minimumValue 3 3 4 6 ≠ some (lowPowerCenter 3 4) := by
  have h := cubic_center_exact (m:=4) (by omega)
  rw [show (4:ℕ)+4/2=6 by decide] at h
  rw [h]
  norm_num [threeCenterCap,lowPowerCenter,F,g,
    show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

#print axioms auditLowPowerEven
#print axioms auditLowPowerOddGateLinear
#print axioms auditLowPowerOddGateSquare
#print axioms auditLowPowerOddSmallAdverse
#print axioms auditLowPowerHighExponentAdverse
#print axioms lowPower_concave_pair
#print axioms lowPower_F_square
#print axioms lowPower_g_nat_mono
#print axioms lowPower_F_nat_mono
#print axioms lowPower_sq_nat_mono
#print axioms lowPower_square_pair_identity
#print axioms lowPower_lift_pair
#print axioms lowPower_even_pair_ordered
#print axioms lowPower_even_pair
#print axioms lowPower_odd_nonzero_ordered
#print axioms lowPower_odd_nonzero
#print axioms lowPowerCenter
#print axioms lowPower_center_even
#print axioms lowPower_center_odd
#print axioms lowPower_center_witness
#print axioms lowPower_center_pair_lower
#print axioms lowPower_trim_pair
#print axioms lowPower_pair_candidate
#print axioms lowPower_center_exact
#print axioms lowPower_native_center
#print axioms lowPower_tuple_upper
#print axioms lowPower_center_pure_upper
#print axioms lowPower_center_prev_lower
#print axioms lowPower_pure_cap
#print axioms lowPower_other_outer
#print axioms lowPower_center_min_candidate
#print axioms lowPower_center_max_of_pure
#print axioms lowPower_even_global
#print axioms lowPower_central_upper
#print axioms lowPower_half_outer_upper
#print axioms lowPower_odd_upper
#print axioms lowPower_odd_global
#print axioms lowPowerP0
#print axioms lowPower_gate_upper_scalar
#print axioms lowPower_gate_lower_scalar
#print axioms lowPower_gate_center_floor
#print axioms lowPowerMass
#print axioms lowPower_mass_pos
#print axioms lowPower_odd_pure_scale
#print axioms lowPower_odd_pair_scale
#print axioms lowPower_odd_gate_pure
#print axioms lowPower_odd_gate_floor
#print axioms lowPower_rounded_edge_bound
#print axioms lowPower_rounded_cost_bound
#print axioms lowPower_round_three_witness
#print axioms lowPower_odd_gate_outer
#print axioms lowPower_odd_large_global
#print axioms lowPower_graph_sq_cast
#print axioms lowPower_part_edge_cap
#print axioms lowPower_sq_rate
#print axioms lowPower_graph_norm_lower
#print axioms lowPower_odd_small_global
#print axioms lowPower_original_global
#print axioms lowPower_odd_large_at_center

#check lowPower_native_center
#check lowPower_even_global
#check lowPower_odd_global
#check lowPower_odd_small_global
#check lowPower_odd_large_global
#check lowPower_odd_large_at_center
#check lowPower_original_global
end
end SparsePartition.RealPower
