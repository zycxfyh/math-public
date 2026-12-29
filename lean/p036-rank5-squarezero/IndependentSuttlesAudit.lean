import RankFiveSuttlesOriginal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace IndependentSuttlesAudit
open RankFiveSuttles RankFiveSuttlesOriginal
open scoped Matrix
def zeroE : Matrix (Fin 2) (Fin 2) ℚ := 0
def nonScalar : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;0,0]
/-- Positive algebraic guard: scalar quotient action can fulfill the
cubic coefficient. Monogenicity is indispensable. -/
theorem scalar_obstruction_control (x y:ℚ) :
    obstruction (0:Matrix (Fin 3) (Fin 3) ℚ) zeroE x y=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [obstruction,zeroE,pencil] 
/-- Negative guard: even one of the three exact tested parameters
detects the non-scalar quotient matrix. -/
theorem nonscalar_obstruction_control :
    obstruction (0:Matrix (Fin 3) (Fin 3) ℚ) nonScalar 0 1≠0 := by
  intro h
  have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℚ=>M 2 1) h
  rw [col01] at hh
  norm_num [nonScalar] at hh

#check RankFiveGeneralBlock.train_cubic_relation
#check RankFiveSuttlesBridge.delta_subquotient
#check RankFiveCubicCoefficient.obstruction_zero
#check RankFiveSuttlesOriginal.no_suttles_subquotient
#print axioms RankFiveSuttlesOriginal.no_suttles_subquotient
#print axioms RankFiveSuttlesBridge.delta_subquotient
#print axioms RankFiveSuttlesOriginal.nonscalar_quotient
#print axioms RankFiveGeneralBlock.train_cubic_relation
#print axioms RankFiveCubicCoefficient.obstruction_zero
#print axioms RankFiveSuttlesOriginal.matrix_pencil_forces_scalar
#print axioms scalar_obstruction_control
#print axioms nonscalar_obstruction_control
end IndependentSuttlesAudit
