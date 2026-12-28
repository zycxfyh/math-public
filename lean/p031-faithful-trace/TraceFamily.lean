import UnimodularTrace
namespace WeaverTrace
universe u v w
variable (R : Type u) [CommRing R] [IsDomain R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Squeeze from a family of module traces. Both hypotheses are explicit:
    the finite monogenic normalization overrings belong to the family, and
    the conductor is contained in every family member. No assertion about
    the maximum-Cohen-Macaulay bridge is made by this declaration. -/
theorem traceFamily_eq_conductor (F : Set (Submodule R R))
    (hmonogenic : ∀ x : integralClosure R K,
      traceSubmodule R (Algebra.adjoin R {(x:K)}) ∈ F)
    (hlower : ∀ I ∈ F, overringConductor R K (integralClosure R K) ≤ I) :
    sInf F = overringConductor R K (integralClosure R K) := by
  apply le_antisymm
  · rw [← monoTrace_eq_normalizationConductor R K]
    unfold monoTrace
    exact le_iInf fun x => sInf_le (hmonogenic x)
  · exact le_sInf hlower
#print axioms traceFamily_eq_conductor
end WeaverTrace
