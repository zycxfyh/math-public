import FiniteNormalization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
namespace WeaverTrace
universe u w
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
theorem dedekind_normalization_of_nonzero_conductor [Ring.DimensionLEOne R]
    (c : R) (hc : c ∈ overringConductor R K (integralClosure R K)) (hne : c ≠ 0) :
    IsDedekindDomain (integralClosure R K) := by
  let : Module.Finite R (integralClosure R K) :=
    finite_overring_of_nonzero_conductor R K (integralClosure R K) c hc hne
  let : IsNoetherianRing (integralClosure R K) := IsNoetherianRing.of_finite R _
  let : IsFractionRing (integralClosure R K) K :=
    integralClosure.isFractionRing_of_finite_extension K K
  let : IsIntegrallyClosed (integralClosure R K) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact (isDedekindDomain_iff (integralClosure R K) K).mpr
    ⟨inferInstance,inferInstance,inferInstance,
      fun {_} => (isIntegrallyClosed_iff K).mp inferInstance⟩
#print axioms dedekind_normalization_of_nonzero_conductor
end WeaverTrace


