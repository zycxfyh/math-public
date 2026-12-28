import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

/- Weaver, On trace ideals and annihilators, arXiv:2612.39942v1, Question 5.1.
   Original trace is the sum of images of R-linear maps. We prove the
   overring identity in the natural fractional-field model first. -/
namespace WeaverTrace
open scoped BigOperators

universe u v w

variable (R : Type u) [CommRing R] [IsDomain R]
variable (M : Type v) [AddCommGroup M] [Module R M]

def traceSubmodule : Submodule R R := ⨆ f : M →ₗ[R] R, LinearMap.range f

variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]

def overringConductor (S : Subalgebra R K) : Submodule R R :=
  ⨅ x : S, (LinearMap.range (Algebra.linearMap R K)).comap
    ((LinearMap.id : R →ₗ[R] R).smulRight (x : K))

theorem map_mul_overring (S : Subalgebra R K) (f : S →ₗ[R] R)
    (y x : S) :
    algebraMap R K (f y) * (x : K) = algebraMap R K (f (y*x)) := by
  obtain ⟨a,b,hb,hfrac⟩ := IsFractionRing.div_surjective R (x : K)
  have hbK : algebraMap R K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hab : algebraMap R K a = (x : K) * algebraMap R K b :=
    (div_eq_iff hbK).mp hfrac
  have hxy : b • (y*x) = a • y := by
    apply Subtype.ext
    simp only [Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap]
    rw [hab]
    ring
  have hfxy := congrArg f hxy
  simp only [map_smul,smul_eq_mul] at hfxy
  have hfK := congrArg (algebraMap R K) hfxy
  simp only [map_mul] at hfK
  apply mul_left_cancel₀ hbK
  calc
    _ = algebraMap R K a * algebraMap R K (f y) := by rw [hab]; ring
    _ = _ := hfK.symm

theorem traceSubmodule_le_conductor (S : Subalgebra R K) :
    traceSubmodule R S ≤ overringConductor R K S := by
  unfold traceSubmodule overringConductor
  apply iSup_le
  intro f
  apply le_iInf
  intro x r hr
  obtain ⟨y,rfl⟩ := hr
  simp only [Submodule.mem_comap,LinearMap.smulRight_apply,LinearMap.id_apply,Algebra.smul_def]
  exact ⟨f (y*x),(map_mul_overring R K S f y x).symm⟩

theorem conductor_le_traceSubmodule (S : Subalgebra R K) :
    overringConductor R K S ≤ traceSubmodule R S := by
  classical
  intro c hc
  have h (x : S) : ∃ r : R, algebraMap R K r = algebraMap R K c * (x : K) := by
    have hx := ((Submodule.mem_iInf _).mp hc) x
    simp only [Submodule.mem_comap,LinearMap.smulRight_apply,LinearMap.id_apply,Algebra.smul_def] at hx
    exact hx
  choose g hg using h
  let f : S →ₗ[R] R :=
    { toFun := g
      map_add' := by
        intro x y
        apply IsFractionRing.injective R K
        simp only [hg,map_add,Subalgebra.coe_add]
        ring
      map_smul' := by
        intro r x
        apply IsFractionRing.injective R K
        change algebraMap R K (g (r • x)) = algebraMap R K (r*g x)
        simp only [hg,map_mul]
        simp only [Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap]
        ring }
  have hone : f 1 = c := by
    apply IsFractionRing.injective R K
    change algebraMap R K (g 1) = algebraMap R K c
    simp [hg]
  apply (le_iSup (fun f : S →ₗ[R] R => LinearMap.range f) f)
  exact ⟨1,hone⟩

theorem traceSubmodule_eq_conductor (S : Subalgebra R K) :
    traceSubmodule R S = overringConductor R K S :=
  le_antisymm (traceSubmodule_le_conductor R K S) (conductor_le_traceSubmodule R K S)

#print axioms traceSubmodule_eq_conductor
end WeaverTrace
