import P032RadicalMatrix
import P032RadicalRankAudit
namespace P032
variable (K : Type*) [Field K]
def unitMatrix (n : ℕ) : Coeff K 1 n n :=
  fun i j _=>if i=j then 1 else 0
theorem unitMatrix_reduced (n : ℕ) : reduced K (unitMatrix K n)=unitLift K n := by
  apply LinearMap.ext
  intro x
  funext ij
  change (∑ j : Fin n, x j * (if ij.2=j then 1 else 0))=x ij.2
  simp [mul_ite]
theorem unitMatrix_exact (n : ℕ) : ExactMatrix K (unitMatrix K n) (unitMatrix K n) := by
  apply (exactMatrix_iff K _ _).mpr
  rw [unitMatrix_reduced]
  exact unit_exact K n
theorem unitMatrix_no_gap :
    ¬ ∃ (B : Rad K 1 0 →ₗ[K] Rad K 1 1)
        (G : Top K 1 →ₗ[K] Rad K 1 0),
        (reduced K (unitMatrix K 1)).comp LinearMap.id=B.comp G := by
  rw [unitMatrix_reduced]
  exact unit_gap_control K
#check P032.matrix_rank_recurrence
#check P032.matrix_strict_rank_bound
#check P032.unitMatrix_exact
#print axioms P032.exact_injective
#print axioms P032.exact_surjective
#print axioms P032.strict_gap_impossible
#print axioms P032.nonexact_zero_control
#print axioms P032.matrixDiff_toSlice
#print axioms P032.exactMatrix_iff
#print axioms P032.matrix_rank_recurrence
#print axioms P032.matrix_strict_rank_bound
#print axioms P032.unitMatrix_exact
#print axioms P032.unitMatrix_no_gap
end P032
