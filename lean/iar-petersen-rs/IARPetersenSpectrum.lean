/- UNCOMPILED. Rational exact switching, native integer characteristic polynomial equality. -/
import IARPetersenGraphs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Cast.Lemmas

namespace IARPetersen
open scoped BigOperators
def matZ {n : Nat} (G : Graph n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if G i j then 1 else 0
def matR (G : Graph 11) : Matrix (Fin 11) (Fin 11) ℚ :=
  (matZ G).map (Int.castRingHom ℚ)
def inSwitch (i : Fin 11) : Bool := ([0,2,6,10] : List (Fin 11)).contains i
def Q2 : Matrix (Fin 11) (Fin 11) ℤ :=
  fun i j => if inSwitch i && inSwitch j then (if i = j then -1 else 1)
             else if i = j then 2 else 0
def Q : Matrix (Fin 11) (Fin 11) ℚ := fun i j => (Q2 i j : ℚ) / 2

theorem q_sq_entries : ∀ i j : Fin 11, (Q * Q) i j =
    (1 : Matrix (Fin 11) (Fin 11) ℚ) i j := by
  simp only [Matrix.one_apply]
  decide +kernel
theorem q_sq : Q * Q = 1 := by
  ext i j
  exact q_sq_entries i j
theorem intertwine_entries : ∀ i j : Fin 11, (matR hostA * Q) i j =
    (Q * matR hostB) i j := by decide +kernel
theorem intertwine : matR hostA * Q = Q * matR hostB := by
  ext i j
  exact intertwine_entries i j
theorem charpoly_rat : (matR hostA).charpoly = (matR hostB).charpoly := by
  have hA : matR hostA = (matR hostA * Q) * Q := by
    rw [mul_assoc,q_sq,mul_one]
  have hB : Q * (matR hostA * Q) = matR hostB := by
    rw [intertwine,← mul_assoc,q_sq,one_mul]
  calc
    (matR hostA).charpoly = ((matR hostA * Q) * Q).charpoly := congrArg Matrix.charpoly hA
    _ = (Q * (matR hostA * Q)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (matR hostB).charpoly := congrArg Matrix.charpoly hB
theorem charpoly_int : (matZ hostA).charpoly = (matZ hostB).charpoly := by
  have hm : (matZ hostA).charpoly.map (Int.castRingHom ℚ) =
      (matZ hostB).charpoly.map (Int.castRingHom ℚ) := by
    simpa only [matR,Matrix.charpoly_map] using charpoly_rat
  exact Polynomial.map_injective (Int.castRingHom ℚ) Rat.intCast_injective hm
def traceSq (G : Graph 11) : ℤ := ∑ i : Fin 11, (matZ G * matZ G) i i
theorem traceSq_controls :
    traceSq hostA = 44 ∧ traceSq hostB = 44 ∧ traceSq hostMutant = 42 := by decide +kernel

end IARPetersen
