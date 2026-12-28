import OverringTrace
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
namespace WeaverTrace

universe u w

variable (R : Type u) [CommRing R] [IsDomain R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]

theorem mem_overringConductor_iff (S : Subalgebra R K) (c : R) :
    c ∈ overringConductor R K S ↔
    ∀ x : S, ∃ r : R, algebraMap R K r = algebraMap R K c * (x : K) := by
  simp only [overringConductor,Submodule.mem_iInf,Submodule.mem_comap,
    LinearMap.smulRight_apply,LinearMap.id_apply, Algebra.smul_def,LinearMap.mem_range]
  rfl

def monoTrace : Submodule R R :=
  ⨅ x : integralClosure R K, traceSubmodule R (Algebra.adjoin R {(x : K)})

theorem integral_adjoin_finite (x : integralClosure R K) :
    Module.Finite R (Algebra.adjoin R {(x : K)}) :=
  Algebra.finite_adjoin_simple_of_isIntegral x.property

/-- The normalization need not itself be module-finite. Its conductor equals
    the intersection of the traces of the finite monogenic overrings. -/
theorem monoTrace_eq_normalizationConductor :
    monoTrace R K = overringConductor R K (integralClosure R K) := by
  apply le_antisymm
  · intro c hc
    apply (mem_overringConductor_iff R K _ c).mpr
    intro x
    have hx := ((Submodule.mem_iInf _).mp hc) x
    rw [traceSubmodule_eq_conductor R K] at hx
    exact (mem_overringConductor_iff R K _ c).mp hx
      ⟨(x : K),Algebra.subset_adjoin (Set.mem_singleton _)⟩
  · intro c hc
    apply (Submodule.mem_iInf _).mpr
    intro x
    rw [traceSubmodule_eq_conductor R K]
    apply (mem_overringConductor_iff R K _ c).mpr
    intro y
    have hS : Algebra.adjoin R {(x : K)} ≤ integralClosure R K :=
      Algebra.adjoin_le_iff.mpr (by
        intro z hz
        have he : z = (x : K) := Set.mem_singleton_iff.mp hz
        subst z
        exact x.property)
    exact (mem_overringConductor_iff R K _ c).mp hc ⟨(y : K),hS y.property⟩

#print axioms integral_adjoin_finite
#print axioms monoTrace_eq_normalizationConductor
end WeaverTrace
