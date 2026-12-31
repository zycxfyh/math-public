import OPL168Nonparallel
import Mathlib.Tactic.NormNum
open OPL168

-- The two diagonals cross in their interiors.
example : properCross (0,0) (2,2) (0,2) (2,0) := by
  rw [proper_crossing_iff]
  norm_num [orient]

-- A shared endpoint is in both closed segments, not a proper crossing.
example : (segment ℚ ((0:ℚ),(0:ℚ)) (1,0) ∩
    segment ℚ ((1:ℚ),(0:ℚ)) (1,1)).Nonempty := by
  apply (nonparallel_closed_intersection_iff (0,0) (1,0) (1,0) (1,1)
    (by norm_num [crossQ])).mpr
  norm_num [orient]

example : ¬ properCross (0,0) (1,0) (1,0) (1,1) := by
  rw [proper_crossing_iff]
  norm_num [orient]

-- Parallel coincident supports do not qualify as proper crossing.
example : ¬ properCross (0,0) (2,0) (1,0) (3,0) := by
  rw [proper_crossing_iff]
  norm_num [orient]

#print axioms cross_params
#print axioms cross_unique
#print axioms param_nonneg
#print axioms param_pos
#print axioms orient_cross_prod
#print axioms common_affine
#print axioms common_affine_unique
#print axioms nonparallel_closed_intersection_iff
#print axioms nonparallel_open_intersection_iff
#print axioms proper_crossing_iff
#print axioms signEq_product_neg
#print axioms proper_crossing_preserved
