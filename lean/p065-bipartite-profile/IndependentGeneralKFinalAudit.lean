import ProfileGeneralKNorm
namespace SparsePartition.RealPower
noncomputable section

/-- A genuinely small-m exception to the eventual outer regime.
The prior exact integer profile supplies the small kernel controls. -/
theorem audit_middle_16_original : minimumValue 3 4 16 25=some 169911 := by
  have h : minimumNat 3 4 16 25=some 169911 := by decide
  have hCast := minimumNat_cast 3 4 16 25 (by decide)
  simp only [Nat.cast_ofNat] at hCast
  rw [hCast,h]
  norm_num
private theorem audit_outer_16_integer : ∀ a : Fin 16, (minimumNat 3 4 16 a).getD 0<169911 := by decide
theorem audit_outer_16_below (a : Fin 16) {c : ℝ} (hc : minimumValue 3 4 16 a=some c) :
    c<169911 := by
  have H := audit_outer_16_integer a
  have hCast := minimumNat_cast 3 4 16 a (by decide)
  simp only [Nat.cast_ofNat] at hCast
  rw [hCast] at hc
  cases h : minimumNat 3 4 16 a with
  | none => simp [h] at hc
  | some n =>
    simp only [h,Option.getD_some] at H
    rw [h,Option.map_some] at hc
    have he := Option.some.inj hc
    rw [←he]
    exact_mod_cast H
theorem audit_m16_outer_not_global (a : Fin 16) :
    minimumValue 3 4 16 a≠some 169911 := by
  intro H
  exact (lt_irrefl _ (audit_outer_16_below a H))

#check general_middle_upper
#check general_cross_exact
#check generalK_large_components
#check generalK_eventual_exact
#check generalK_original_graph_eventual
#check generalK_bipartite_asymptotic
#check generalK_norm_asymptotic
#print axioms audit_middle_16_original
#print axioms audit_outer_16_below
#print axioms audit_m16_outer_not_global
#print axioms general_cross_balance
#print axioms general_cutoff_gates
#print axioms general_outer_floor_witness
#print axioms general_outer_uniform_upper
#print axioms general_balanced_multiple
#print axioms general_balanced_step
#print axioms general_balanced_monotone
#print axioms general_cross_exists
#print axioms generalCut
#print axioms generalOuterMaximum
#print axioms general_cross_controls
#print axioms general_cross_exact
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
#print axioms generalMiddleCap
#print axioms general_middle_upper
#print axioms generalK_norm_asymptotic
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
#print axioms generalKLimit
#print axioms generalK_large_components
#print axioms generalK_eventual_exact
#print axioms generalK_original_graph_eventual
#print axioms generalK_bipartite_asymptotic
end
end SparsePartition.RealPower
