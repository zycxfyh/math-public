import IndependentP045Audit
import Mathlib.Algebra.BigOperators.Fin
namespace P045Fresh
open P045
open scoped BigOperators
def sides (i : Fin 3) : ℕ := if i=0 then 4 else 7
noncomputable def per (i : Fin 3) : ℝ := 2*Real.sqrt (sampleA (sides i))
theorem side_count : (∑ i : Fin 3,(sides i:ℝ))≤6*(Fintype.card (Fin 3):ℝ)+0 := by
  norm_num [Fin.sum_univ_succ,sides]
theorem side_min (i : Fin 3) : 3≤sides i := by unfold sides; split <;> omega
theorem finite0_actual :
    2*factor0*Real.sqrt (sampleA 6)*(Fintype.card (Fin 3):ℝ)-2*factor0*Real.sqrt (sampleA 6)*0
      ≤ ∑ i : Fin 3,per i :=
  finite_factor0 1 sampleA sampleAreas sides side_min per (fun _ => le_rfl) 0 (by norm_num) side_count
theorem finite1_actual :
    2*factor1*Real.sqrt (sampleA 6)*(Fintype.card (Fin 3):ℝ)-2*factor1*Real.sqrt (sampleA 6)*0
      ≤ ∑ i : Fin 3,per i :=
  finite_factor1 1 sampleA sampleAreas (by norm_num [sampleA]) sides side_min per (fun _ => le_rfl) 0 (by norm_num) side_count
theorem old_comparison_exact : wangRho < factor0 ∧ factor0 < factor1 :=
  ⟨factor0_strictly_improves_wang,by norm_num [factor0,factor1]⟩
#print axioms finite0_actual
#print axioms finite1_actual
#print axioms old_comparison_exact
#print axioms P045.finite_factor0
#print axioms P045.finite_factor1
#print axioms P045.dropped_half_cap_negative
end P045Fresh
