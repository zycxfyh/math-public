import IndependentMiddlePowerAudit
namespace SparsePartition.RealPower
theorem reject_pure_h16 : minimumValue (9/4) 3 32 48 ≠ some (middlePair 16 (9/4) 0) := by
  intro h
  have H := (middle_native_unique_interior (z:=0) (by omega)).mp (by simpa using h)
  omega
theorem reject_balanced_h16 : minimumValue (9/4) 3 32 48 ≠ some (middlePair 16 (9/4) 8) := by
  intro h
  have H := (middle_native_unique_interior (z:=8) (by omega)).mp h
  omega
#print axioms middle_center_candidates
#print axioms middle_center_minimum_iff
#print axioms middle_center_original_cost_iff
#print axioms middle_center_balanced
#print axioms middlePair
#print axioms middlePairD
#print axioms middlePair_deriv
#print axioms middlePair_sign
#print axioms middlePairD_positive_propagates
#print axioms middlePairD_high_negative
#print axioms middlePair_slope
#print axioms middleStep
#print axioms middleStep_slope
#print axioms middleStep_positive_propagates
#print axioms middleStep_high_negative
#print axioms middleThresholdCondition
#print axioms middlePair_minimal_iff
#print axioms middle_balanced_minimal
#print axioms middle_threshold_two_slots
#print axioms middle_minimizers_unique_off_threshold
#print axioms middleLog
#print axioms middleLogD
#print axioms middleLogN
#print axioms middleLog_one
#print axioms middleLog_deriv
#print axioms middleLogD_eq
#print axioms middleLogN_strict
#print axioms middleLog_slope
#print axioms middleLog_negative_propagates
#print axioms middleLog_high_negative
#print axioms middle_ordered_increment
#print axioms middleStep_exponent_negative
#print axioms middlePair_two
#print axioms middleStep_two_positive
#print axioms middleStep_continuousOn
#print axioms middleStep_threshold
#print axioms middleThreshold
#print axioms middleThreshold_spec
#print axioms middleThreshold_strictMono
#print axioms middle_nine_four_upper
#print axioms middle_nine_four_lower
#print axioms middle_nine_four_equal
#print axioms middle_interior_control
#print axioms middle_native_unique_interior
#print axioms reject_pure_h16
#print axioms reject_balanced_h16
end SparsePartition.RealPower
