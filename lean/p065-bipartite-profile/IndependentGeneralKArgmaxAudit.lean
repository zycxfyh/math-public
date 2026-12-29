import ProfileGeneralKArgmaxNative

namespace SparsePartition.RealPower
noncomputable section

theorem audit_general_strict_step : generalBalancedScore 3 20 4 4 < generalBalancedScore 3 20 4 5 := by
  exact general_balanced_strict_of_step (p:=3) (k:=4) (m:=20) (q:=3)
    (by norm_num) (by omega) (by omega)
    (fun a _ => general_argmax_increment (by omega)) 4 5 (by omega) (by omega)

theorem audit_general_odd_midpoint_adverse : ¬ F 5 3 3 < F 5 3 2 := by
  norm_num [F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

theorem audit_general_high_strict : F 7 3 5 < F 7 3 4 :=
  general_argmax_high_strict (p:=3) (m:=7) (a:=4) (b:=5) (by norm_num) (by omega) (by omega) (by omega)

theorem audit_general_last_boundary :
    ∃ j, 3≤j ∧ j≤4 ∧
      generalBalancedScore 3 6 4 3≤F 6 3 3 ∧
      generalBalancedScore 3 6 4 4≤F 6 3 4 ∧ j=4 := by
  have h3 : generalBalancedScore 3 6 4 3≤F 6 3 3 := by
    norm_num [generalBalancedScore,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have h4 : generalBalancedScore 3 6 4 4≤F 6 3 4 := by
    norm_num [generalBalancedScore,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  obtain ⟨j,hj,ht,_,_,hlast⟩ := general_argmax_last_cross (p:=3) (k:=4) (m:=6) (q:=1)
    ⟨4,by omega,by omega,h4⟩
  have he := hlast 4 (by omega) (by omega) h4
  exact ⟨j,by omega,by omega,h3,h4,by omega⟩

#print axioms general_balanced_strict_of_step
#print axioms general_argmax_of_strict_bounds
#print axioms general_argmax_location
#print axioms general_argmax_increment
#print axioms general_argmax_high_strict
#print axioms general_argmax_single_bound
#print axioms general_argmax_last_cross
#print axioms general_argmax_flip
#print axioms general_argmax_scalar_cross
#print axioms general_argmax_balanced_lower
#print axioms general_argmax_jupper
#print axioms general_argmax_floor_data
#print axioms generalK_argmax_large_components
#print axioms generalK_argmax_eventual
#print axioms general_argmax_native_min_iff
#print axioms generalK_argmax_original_eventual
#print axioms audit_general_strict_step
#print axioms audit_general_odd_midpoint_adverse
#print axioms audit_general_high_strict
#print axioms audit_general_last_boundary
#check generalK_argmax_large_components
#check generalK_argmax_eventual
#check generalK_argmax_original_eventual
end
end SparsePartition.RealPower
