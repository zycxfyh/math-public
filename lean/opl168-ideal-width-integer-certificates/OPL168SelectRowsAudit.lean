import OPL168SelectRows
import Mathlib.Tactic.NormNum
open Matrix OPL168

def testA : Matrix (Fin 1) (Fin 1) ℤ := 1

example : ∃ r : Fin 1 → Fin 1, (testA.submatrix r id).det ≠ 0 := by
  apply select_nonsingular_rows
  intro d hd
  have hm : (testA.map fun a : ℤ => (a : ℚ)) = 1 := by
    ext i j
    have he : i = j := Subsingleton.elim _ _
    subst j
    simp [testA, Matrix.one_apply]
  rw [hm, one_mulVec] at hd
  exact hd

-- A nonzero direction in the kernel of the zero one-by-one matrix.
example : ∃ d : Fin 1 → ℚ, d ≠ 0 ∧
    (0 : Matrix (Fin 1) (Fin 1) ℚ) *ᵥ d = 0 := by
  refine ⟨fun _ => 1, ?_, zero_mulVec _⟩
  intro h
  have he := congrFun h (0 : Fin 1)
  norm_num at he

#print axioms select_nonsingular_rows
