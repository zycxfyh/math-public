import MonogenicTrace
namespace WeaverTrace
open scoped BigOperators

universe u v w
variable (R : Type u) [CommRing R] [IsDomain R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The algebraic descent of a unimodular normalization profile. The
    existence of such a profile for each finite nonzero torsionfree module
    over a one-dimensional local domain is a separate theorem obligation. -/
theorem trace_overring_le_of_unimodular_profile (S : Subalgebra R K) (k : ℕ)
    (fs : Fin k → M →ₗ[R] S) (xs : Fin k → M)
    (h : ∑ i, fs i (xs i) = 1) :
    traceSubmodule R S ≤ traceSubmodule R M := by
  classical
  unfold traceSubmodule
  apply iSup_le
  intro g r hr
  obtain ⟨y,rfl⟩ := hr
  let mulY : S →ₗ[R] S :=
    { toFun := fun z => y*z
      map_add' := by intro a b; exact mul_add y a b
      map_smul' := by
        intro c z
        simp only [RingHom.id_apply,Algebra.smul_def]
        ring }
  have hterm (i : Fin k) :
      g (y * fs i (xs i)) ∈ ⨆ f : M →ₗ[R] R, LinearMap.range f := by
    apply le_iSup (fun f : M →ₗ[R] R => LinearMap.range f)
      (g.comp (mulY.comp (fs i)))
    exact ⟨xs i,rfl⟩
  have hsum := Submodule.sum_mem (t := Finset.univ) (⨆ f : M →ₗ[R] R,LinearMap.range f)
    (fun i _ => hterm i)
  rw [← map_sum g, ← Finset.mul_sum, h, mul_one] at hsum
  exact hsum

theorem conductor_le_trace_of_unimodular_profile (S : Subalgebra R K) (k : ℕ)
    (fs : Fin k → M →ₗ[R] S) (xs : Fin k → M)
    (h : ∑ i, fs i (xs i) = 1) :
    overringConductor R K S ≤ traceSubmodule R M := by
  rw [← traceSubmodule_eq_conductor R K]
  exact trace_overring_le_of_unimodular_profile R K M S k fs xs h

#print axioms trace_overring_le_of_unimodular_profile
#print axioms conductor_le_trace_of_unimodular_profile
end WeaverTrace
