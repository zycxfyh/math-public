import OPL168Parallel
import Mathlib.Tactic.NormNum
open OPL168

-- Collinear overlap and collinear disjoint segments.
example : (segment ℚ ((0:ℚ),(0:ℚ)) (3,0) ∩
    segment ℚ ((1:ℚ),(0:ℚ)) (4,0)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

example : ¬ (segment ℚ ((0:ℚ),(0:ℚ)) (1,0) ∩
    segment ℚ ((2:ℚ),(0:ℚ)) (3,0)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

-- Reversed parallel noncollinear segments, overlapping x projections.
example : ¬ (segment ℚ ((0:ℚ),(0:ℚ)) (3,0) ∩
    segment ℚ ((3:ℚ),(1:ℚ)) (0,1)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

-- Degenerate point segment: member and non-member.
example : (segment ℚ ((1:ℚ),(1:ℚ)) (1,1) ∩
    segment ℚ ((0:ℚ),(0:ℚ)) (2,2)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

example : ¬ (segment ℚ ((1:ℚ),(0:ℚ)) (1,0) ∩
    segment ℚ ((0:ℚ),(0:ℚ)) (2,2)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

-- Touching endpoints remain part of the closed intersection.
example : (segment ℚ ((0:ℚ),(0:ℚ)) (1,0) ∩
    segment ℚ ((1:ℚ),(0:ℚ)) (2,0)).Nonempty := by
  rw [closed_intersection_iff]
  norm_num [orient,OverlapQ,BetweenQ]

#print axioms overlap_common
#print axioms orient_affine
#print axioms parallel_orient_zero
#print axioms line_same_x
#print axioms line_same_y
#print axioms parallel_closed_witness
#print axioms parallel_closed_necessary
#print axioms closed_intersection_iff
#print axioms overlap_preserved
#print axioms signEq_product_nonpos
#print axioms closed_intersection_preserved
