import RankFiveQ1DoubleCoefficients
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
noncomputable section
namespace RankFiveQ1DoubleAudit
open RankFiveQ1DoubleWord
def a : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i=0 ∧ j=1 then 1 else 0
def n : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i=1 ∧ j=0 then 1 else 0
theorem zero_control : FiveWords (0:ℤ) 0 := by
  exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
theorem square_controls : a*a=0 ∧ n*n=0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [a,n,Matrix.mul_apply,Fin.sum_univ_two]
theorem insufficient_nilpotence : ¬ FiveWords a n := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h.ANANA
  norm_num [a,n,Matrix.mul_apply,Fin.sum_univ_two] at he
#check @reduced_from_coefficients
#check @four_A_zero
#print axioms reduced_from_coefficients
#print axioms four_A_zero
#print axioms zero_control
#print axioms square_controls
#print axioms insufficient_nilpotence
end RankFiveQ1DoubleAudit