import UnimodularTrace
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Noetherian.Basic
namespace WeaverTrace
universe u w
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
theorem finite_overring_of_nonzero_conductor (S : Subalgebra R K) (c : R)
    (hc : c ∈ overringConductor R K S) (hne : c ≠ 0) : Module.Finite R S := by
  classical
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
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    change g x = g y at hxy
    have h' := congrArg (algebraMap R K) hxy
    rw [hg,hg] at h'
    have hcK : algebraMap R K c ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hne
    exact mul_left_cancel₀ hcK h'
  let : IsNoetherian R S := isNoetherian_of_injective f hf
  infer_instance
#print axioms finite_overring_of_nonzero_conductor
end WeaverTrace


