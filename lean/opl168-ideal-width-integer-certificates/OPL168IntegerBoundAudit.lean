import OPL168IntegerBound
import Mathlib.Tactic.NormNum
open OPL168 Matrix

def boundTwo : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
def boundOne : Fin 1 → ℤ := fun _ => 1
theorem boundTwoSolution :
    (boundTwo.map fun a : ℤ => (a : ℚ)) *ᵥ (fun _ => (1:ℚ)/2) = fun i => (boundOne i : ℚ) := by
  funext i
  norm_num [boundTwo,boundOne,Matrix.mulVec,dotProduct,Fin.sum_univ_one]
example : |boundTwo.cramer boundOne (0 : Fin 1)| ≤ 1 := by
  simpa using cramer_bound boundTwo boundOne 2 (by decide)
    (by intro i j; norm_num [boundTwo]) (by intro i; norm_num [boundOne]) (0 : Fin 1)
#print axioms det_one_small_column
#print axioms cramer_bound
#print axioms bounded_integer_scale
