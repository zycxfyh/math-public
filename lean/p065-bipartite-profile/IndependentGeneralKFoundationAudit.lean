import ProfileGeneralKGrid
namespace SparsePartition.RealPower
noncomputable section
private lemma audit_cube (x:ℝ) : x^(3:ℝ)=x^3 := by
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
private lemma audit_square (x:ℝ) : x^(2:ℝ)=x^2 := by
  rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
private lemma audit_support3 : tangent 3 (7/40) (19/50) ≤ F 1 3 (19/50) := by
  norm_num [tangent,D,F,g,audit_cube,audit_square]
private lemma audit_large3 : (4:ℝ)*F 1 3 (7/40)<F 1 3 (19/50) := by
  norm_num [F,g,audit_cube]
theorem audit_general_outer43 : minimumValue 3 4 64 43=some 736314327 := by
  rw [general_outer_minimum (q:=11) (v:=7/40) (h:=19/50)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num [quarter]) (by norm_num) (by norm_num [half])
    audit_support3 audit_large3]
  norm_num [generalOuterScore,generalBalancedScore,F,g,audit_cube]
theorem audit_general_outer44 : minimumValue 3 4 64 44=some 681472000 := by
  rw [general_outer_minimum (q:=11) (v:=7/40) (h:=19/50)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num [quarter]) (by norm_num) (by norm_num [half])
    audit_support3 audit_large3]
  norm_num [generalOuterScore,generalBalancedScore,F,g,audit_cube]
theorem audit_wrong_balanced43 : minimumValue 3 4 64 43≠some 751929861 := by
  rw [audit_general_outer43]; norm_num
#check generalK_strict_middle_cap
#check generalK_cutoff_exists
#check middle_minimum_two_balanced
#check general_outer_minimum
#print axioms audit_general_outer43
#print axioms audit_general_outer44
#print axioms audit_wrong_balanced43
#print axioms generalRoot_bounds
#print axioms third_root_cube
#print axioms endpoint_gamma_secant
#print axioms endpoint_gap_large
#print axioms endpoint_root_lower
#print axioms endpoint_gap_small_transfer
#print axioms generalK_endpoint_gap
#print axioms generalK_strict_middle_cap
#print axioms general_grid_affine
#print axioms general_cost_nonneg
#print axioms general_cost_low_mono
#print axioms general_balanced_affine
#print axioms general_primary_row_lower
#print axioms general_outer_minimum
#print axioms interiorWeight
#print axioms interiorEndpointWeight
#print axioms interiorQ
#print axioms generalRoot
#print axioms generalUnit
#print axioms generalK_positive_root_pow
#print axioms interior_weight_power
#print axioms interior_weight_endpoint
#print axioms interior_weighted_g
#print axioms interior_cap_of_endpoint
#print axioms interiorQ_large_bound
#print axioms interiorQ_of_small_poly
#print axioms generalBalancedScore
#print axioms rounded_residual_realized
#print axioms rounded_residual_upper
#print axioms middle_two_quotas
#print axioms outer_complement_candidate_single
#print axioms generalOuterScore
#print axioms outer_minimum_of_primary_rows
#print axioms middle_minimum_two_balanced
#print axioms smallInteriorGapPoly
#print axioms smallInteriorGapParams4
#print axioms smallInteriorGap4
#print axioms smallInteriorGapParams5
#print axioms smallInteriorGap5
#print axioms smallInteriorGapParams6
#print axioms smallInteriorGap6
#print axioms smallInteriorGapParams7
#print axioms smallInteriorGap7
#print axioms generalK_root_geometry
#print axioms generalK_crossing_geometry
#print axioms generalK_cross_tangent_gap
#print axioms generalK_cutoff_exists
end
end SparsePartition.RealPower
