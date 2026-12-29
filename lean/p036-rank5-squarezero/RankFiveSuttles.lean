import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace RankFiveSuttles

open Matrix
variable {K : Type*} [CommRing K]

/-- In the chosen Suttles pencil basis, all cubes vanish. -/
def pencil (x y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, x, 0; y, 0, -x; 0, y, 0]

def obstruction (B : Matrix (Fin 3) (Fin 3) K)
    (E : Matrix (Fin 2) (Fin 2) K) (x y : K) : Matrix (Fin 3) (Fin 3) K :=
  pencil x y * pencil x y * B * pencil x y +
  pencil x y * B * pencil x y * pencil x y +
  pencil x y * pencil x y *
    pencil (E 0 0 * x + E 0 1 * y) (E 1 0 * x + E 1 1 * y)

theorem pencil_cube_zero (x y : K) :
    pencil x y * pencil x y * pencil x y = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem row10 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 1 0 1 2 = B 2 0 := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

theorem col10 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 1 0 0 1 = -B 2 0 - E 1 0 := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

theorem row01 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 0 1 1 0 = B 0 2 := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

theorem col01 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 0 1 2 1 = B 0 2 + E 0 1 := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

theorem row11 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 1 1 1 0 = B 0 0 + B 0 2 - B 2 0 - B 2 2 := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

theorem col11 (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K) :
    obstruction B E 1 1 0 1 =
      B 0 0 + B 0 2 - B 2 0 - B 2 2 +
      (E 0 0 + E 0 1 - E 1 0 - E 1 1) := by
  simp only [obstruction, pencil, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp <;> ring

/-- The cubic coefficient identity, even tested only at the three
indicated parameter values, forces the two-dimensional action scalar. -/
theorem quotient_scalar
    (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K)
    (h10 : obstruction B E 1 0 = 0)
    (h01 : obstruction B E 0 1 = 0)
    (h11 : obstruction B E 1 1 = 0) :
    E 0 1 = 0 ∧ E 1 0 = 0 ∧ E 0 0 = E 1 1 := by
  have hB31 : B 2 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 1 2) h10
    simpa [row10] using h
  have hE21 : E 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 1) h10
    simpa [col10, hB31] using h
  have hB13 : B 0 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 1 0) h01
    simpa [row01] using h
  have hE12 : E 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 2 1) h01
    simpa [col01, hB13] using h
  have hBell : B 0 0 + B 0 2 - B 2 0 - B 2 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 1 0) h11
    simpa [row11] using h
  have hEdiag : E 0 0 = E 1 1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 1) h11
    have hh : E 0 0 - E 1 1 = 0 := by
      simpa [col11, hBell, hE12, hE21] using h
    exact sub_eq_zero.mp hh
  exact ⟨hE12,hE21,hEdiag⟩

theorem scalar_matrix
    (B : Matrix (Fin 3) (Fin 3) K) (E : Matrix (Fin 2) (Fin 2) K)
    (h : ∀ x y, obstruction B E x y = 0) :
    E = E 0 0 • (1 : Matrix (Fin 2) (Fin 2) K) := by
  rcases quotient_scalar B E (h 1 0) (h 0 1) (h 1 1) with ⟨h12,h21,hd⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h12,h21,hd, Matrix.one_apply]

#print axioms pencil_cube_zero
#print axioms quotient_scalar
#print axioms scalar_matrix
end RankFiveSuttles
