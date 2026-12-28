/- Actual original IMM property for constructed faithful split modules.
   Uses native module ranges and ideal products, not encoded matrix counts. -/
import SplitThreeEndomorphismBridge
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
set_option autoImplicit false
open scoped Pointwise
namespace P029.ActualIMM
open P029.NativeCriterion P029.SplitRing P029.EndomorphismBridge
variable {k : Type*} [Field k] {u : Nat}

def IsIMM (R0 M0 : Type*) [CommRing R0] [AddCommGroup M0] [Module R0 M0] : Prop :=
  ∀ f : M0 →ₗ[R0] M0, ∃ I : Ideal R0,
    LinearMap.range f = I • (⊤ : Submodule R0 M0)

theorem line_kernel_implies_IMM (rho : H k →ₗ[k] Rect k u)
    (hL : ∀ w : W k,w ≠ 0 → LineRealized (Set.range rho) w)
    (hK : CommonKernelZero (Set.range rho)) :
    letI := actionModule rho
    IsIMM (R k) (V k u) := by
  classical
  letI := actionModule rho
  intro f
  obtain ⟨t,C,hf⟩ := actual_endomorphism_diagonal rho hL hK f
  by_cases ht:t=0
  · let S := LinearMap.range f
    let I : Ideal (R k) :=
      { carrier := {r | ∀ z : V k u, r • z ∈ S}
        zero_mem' := by
          intro z
          change (0 : R k) • z ∈ S
          rw [zero_smul (R k) z]
          exact S.zero_mem
        add_mem' := by intro r s hr hs z; rw [add_smul]; exact S.add_mem (hr z) (hs z)
        smul_mem' := by
          intro r s hs z
          change (r*s) • z ∈ S
          rw [mul_smul]
          exact S.smul_mem r (hs z) }
    refine ⟨I,le_antisymm ?_ ?_⟩
    · rintro m ⟨z,rfl⟩
      have hz : f z=(0,C.mulVec z.1) := by rw [hf,ht]; simp
      rw [hz]
      by_cases hw:C.mulVec z.1=0
      · rw [hw]
        exact (I • (⊤ : Submodule (R k) (V k u))).zero_mem
      obtain ⟨h,⟨a,rfl⟩,⟨x,hx⟩,hl⟩ := hL (C.mulVec z.1) hw
      have ha : (TrivSqZeroExt.inr a : R k) ∈ I := by
        intro v
        rw [radical_action]
        obtain ⟨b,hb⟩ := hl v.1
        refine ⟨(b • z.1,0),?_⟩
        rw [hf,ht]
        simp [Matrix.mulVec_smul,hb]
      have hp := Submodule.smul_mem_smul ha
        (Submodule.mem_top : ((x,0) : V k u) ∈ (⊤ : Submodule (R k) (V k u)))
      rw [radical_action,hx] at hp
      exact hp
    · apply Submodule.smul_le.mpr
      intro r hr z hz
      exact hr z
  · have hsur : Function.Surjective f := by
      intro z
      let x := t⁻¹ • z.1
      refine ⟨(x,t⁻¹ • (z.2-C.mulVec x)),?_⟩
      rw [hf]
      apply Prod.ext
      · change t • (t⁻¹ • z.1)=z.1
        rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
      · change C.mulVec x+t • (t⁻¹ • (z.2-C.mulVec x))=z.2
        rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
        abel
    exact ⟨⊤,by rw [Submodule.top_smul,LinearMap.range_eq_top.mpr hsur]⟩

theorem faithful_IMM_realization (rho : H k →ₗ[k] Rect k u)
    (hrho : Function.Injective rho) (hu:0<u)
    (hL : ∀ w : W k,w ≠ 0 → LineRealized (Set.range rho) w)
    (hK : CommonKernelZero (Set.range rho)) :
    letI := actionModule rho
    FaithfulSMul (R k) (V k u) ∧ IsIMM (R k) (V k u) :=
  ⟨action_faithful rho hrho hu,line_kernel_implies_IMM rho hL hK⟩

#print axioms line_kernel_implies_IMM
#print axioms faithful_IMM_realization
end P029.ActualIMM
