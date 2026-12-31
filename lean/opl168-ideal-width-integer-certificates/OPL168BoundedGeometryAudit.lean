import OPL168BoundedGeometry
import Mathlib.Tactic.NormNum
open OPL168

#print axioms finite_positive_row_scale
#print axioms bounded_preserve_matrix_signs
#print axioms pair_row_eval
#print axioms triple_row_eval
#print axioms geometry_rows_bound
#print axioms fixed_x_bounded_signs
#print axioms bounded_ideal_geometry
#print axioms width_interval_bounded_ideal
#print axioms width_interval_rational_to_integer

def testX (i : Fin 3) : ℤ := (i.val:ℤ)
def testY (i : Fin 3) : ℚ := (i.val:ℚ)^2/2

example : matrixRows (geometryRows testX) (.inl (0,1)) testY = 1/2 := by
  rw [pair_row_eval]
  norm_num [testY]

example : matrixRows (geometryRows testX) (.inr (0,1,2)) testY = 1 := by
  rw [triple_row_eval]
  norm_num [testX,testY,orient]

example : matrixRows (geometryRows testX) (.inr (1,1,2)) testY = 0 := by
  rw [triple_row_eval]
  norm_num [testX,testY,orient]
