/- Two concrete consequences in the actual ring-module setting:
   every injective (2,2) action and the canonical (3,2) dependent action
   gives a faithful IMM module over any field. -/
import SplitThreeActualIMM
import SplitThreeNativeHyperplaneDraft
import SplitThreeNativeNormalFormsDraft
set_option autoImplicit false
namespace P029.ActualCases
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms
open P029.SplitRing P029.ActualIMM

variable {k : Type*} [Field k]

theorem every_injective_hyperplane_action (rho : H k →ₗ[k] Rect k 2)
    (h : Function.Injective rho) :
    letI := actionModule rho
    FaithfulSMul (R k) (V k 2) ∧ IsIMM (R k) (V k 2) := by
  have hdim : Module.finrank k rho.range=3 := by
    rw [LinearMap.finrank_range_of_inj h]
    simp [H]
  obtain ⟨hK,hL⟩ := hyperplane_good rho.range hdim
  exact faithful_IMM_realization rho h (by decide) hL hK

def dependentRho : H k →ₗ[k] Rect k 3 where
  toFun a := dependentForm (a 0) (a 1) (a 2)
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dependentForm]
  map_smul' r a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dependentForm]

theorem dependentRho_injective :
    Function.Injective (dependentRho : H k →ₗ[k] Rect k 3) := by
  intro a b he
  funext i
  fin_cases i
  · simpa [dependentRho,dependentForm] using congrFun (congrFun he 0) 0
  · simpa [dependentRho,dependentForm] using congrFun (congrFun he 1) 0
  · simpa [dependentRho,dependentForm] using congrFun (congrFun he 0) 1

theorem dependentRho_range :
    Set.range (dependentRho : H k →ₗ[k] Rect k 3) =
      spaceOf (dependentForm : k → k → k → M23 k) := by
  ext h
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a 0,a 1,a 2,rfl⟩
  · rintro ⟨s,t,v,rfl⟩
    exact ⟨![s,t,v],rfl⟩

theorem dependent_genuine_faithful_IMM :
    letI := actionModule (dependentRho : H k →ₗ[k] Rect k 3)
    FaithfulSMul (R k) (V k 3) ∧ IsIMM (R k) (V k 3) := by
  have hL : ∀ w : W k,w ≠ 0 → LineRealized (Set.range (dependentRho : H k →ₗ[k] Rect k 3)) w := by
    rw [dependentRho_range]
    exact fun w _=>dependent_realizes_all w
  have hK : CommonKernelZero (Set.range (dependentRho : H k →ₗ[k] Rect k 3)) := by
    rw [dependentRho_range]
    exact dependent_common_kernel_zero
  exact faithful_IMM_realization dependentRho dependentRho_injective (by decide) hL hK

#print axioms every_injective_hyperplane_action
#print axioms dependentRho_injective
#print axioms dependentRho_range
#print axioms dependent_genuine_faithful_IMM
end P029.ActualCases
