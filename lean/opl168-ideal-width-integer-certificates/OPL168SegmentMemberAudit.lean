import OPL168SegmentMember
import Mathlib.Tactic.NormNum
open OPL168

example : ((1:ℚ), (1:ℚ)) ∈ segment ℚ ((0:ℚ),(0:ℚ)) (2,2) := by
  rw [segment_iff_box_orient]
  norm_num [orient,BetweenQ]

-- Collinearity alone does not imply closed-segment membership.
example : orient (0,0) (1,0) (2,0)=0 ∧
    ((2:ℚ),(0:ℚ)) ∉ segment ℚ ((0:ℚ),(0:ℚ)) (1,0) := by
  rw [segment_iff_box_orient]
  norm_num [orient,BetweenQ]

example : ((0:ℚ),(0:ℚ)) ∈ segment ℚ ((0:ℚ),(0:ℚ)) (0,0) := by
  rw [segment_iff_box_orient]
  norm_num [orient,BetweenQ]

example : ((0:ℚ),(1:ℚ)) ∉ segment ℚ ((0:ℚ),(0:ℚ)) (0,0) := by
  rw [segment_iff_box_orient]
  norm_num [orient,BetweenQ]

#print axioms between_affine
#print axioms affine_of_between
#print axioms segment_iff_box_orient
#print axioms signEq_le
#print axioms between_preserved
#print axioms segment_membership_preserved
#print axioms width_two_segment_compression
