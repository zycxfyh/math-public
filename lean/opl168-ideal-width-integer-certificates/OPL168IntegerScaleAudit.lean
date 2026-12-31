import OPL168IntegerScale
import Mathlib.Tactic.NormNum
open OPL168
open Matrix
-- One-dimensional system 2*y=1, integral certificate z=1, not y itself.
def aTwo : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
theorem two_solution :
    (aTwo.map fun a : ℤ => (a : ℚ)) *ᵥ (fun _ => (1:ℚ)/2) = fun _ => 1 := by
  funext i
  norm_num [aTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
example : ∃ z : Fin 1 → ℤ, ∀ i,
    (z i : ℚ) = |(aTwo.det : ℚ)| * ((1:ℚ)/2) :=
  integer_scale aTwo (fun _ => 1) (fun _ => (1:ℚ)/2) two_solution
example : (2:ℚ)*(1/2) = 1 := by norm_num
example : orient (0,0) (1,1/2) (2,2) = 1 := by norm_num [orient]
example : orient (0,0) (1,1) (2,4) = 2 := by norm_num [orient]
#print axioms adjugate_integral_scale
#print axioms integer_scale
#print axioms integer_scale_certificate
#print axioms orient_scale
