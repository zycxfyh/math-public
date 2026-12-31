import OPL168BoundedSystem
import Mathlib.Tactic.NormNum
open Matrix OPL168

-- Actual two-row integer system x >= 0, x >= 1.
def testA : Matrix Bool (Fin 1) ℤ := fun _ _ => 1
def testB : Bool → ℤ := fun j => if j then 1 else 0

theorem test_row (j : Bool) (y : Fin 1 → ℚ) :
    matrixRows testA j y = y 0 := by
  rw [matrixRows_apply]
  simp [Matrix.mulVec, dotProduct, testA, Fin.sum_univ_one]

example : ∃ z : Fin 1 → ℤ,
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    ∀ j, testB j ≤ (testA *ᵥ z) j := by
  have h := bounded_sign_system testA testB 1 (by norm_num)
    (by intro j i; norm_num [testA])
    (by intro j; cases j <;> simp [testB])
    (by intro i; refine ⟨false, by norm_num [testB], ?_⟩
        intro x
        have he : i = 0 := Subsingleton.elim _ _
        rw [he,test_row])
    (by refine ⟨fun _ => 1,?_⟩
        intro j
        rw [test_row]
        cases j <;> norm_num [testB])
  simpa using h

-- Same coefficient cap C=1,n=1, but RHS=2 violates the hypothesis.
-- The rational system x >= 0, x >= 2 is feasible (x=2), yet no
-- integer x in the claimed interval [0,1] works.
example : ¬ ∃ z : Fin 1 → ℤ, z 0 ≤ 1 ∧ 2 ≤ z 0 := by
  rintro ⟨z,h1,h2⟩
  omega

#print axioms matrixRows_apply
#print axioms bounded_sign_system
