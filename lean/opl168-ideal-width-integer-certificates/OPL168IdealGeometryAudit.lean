import OPL168IdealGeometry
import Mathlib.Tactic.NormNum
open OPL168

#print axioms shorter_endpoint_mem
#print axioms incident_singleton_iff
#print axioms child_order_iff_orient
#print axioms geometric_ideal_preserved
#print axioms geometric_ideal_iff
#print axioms width_two_geometric_ideal

example : segment ℚ ((0,0):ℚ×ℚ) (1,0) ∩ segment ℚ ((0,0):ℚ×ℚ) (-1,0) = {(0,0)} := by
  apply (incident_singleton_iff _ _ _ (by norm_num) (by norm_num)).mpr
  constructor <;> rw [segment_iff_box_orient] <;> norm_num [BetweenQ,orient]

example : downSlope ((0,2):ℚ×ℚ) (-1,1) < downSlope ((0,2):ℚ×ℚ) (1,0) := by
  norm_num [downSlope]

example : ¬(segment ℚ ((0,0):ℚ×ℚ) (1,0) ∩ segment ℚ ((0,0):ℚ×ℚ) (2,0) = {(0,0)}) := by
  rw [incident_singleton_iff _ _ _ (by norm_num) (by norm_num),
    segment_iff_box_orient,segment_iff_box_orient]
  norm_num [BetweenQ,orient]
