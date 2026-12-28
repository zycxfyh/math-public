import NonzeroFunctional
import TraceFamily
namespace WeaverTrace
universe u v w
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.IsTorsionFree R M] [Nontrivial M]
theorem conductor_le_trace_torsionFree :
    overringConductor R K (integralClosure R K) ≤ traceSubmodule R M := by
  intro c hc
  by_cases h : c = 0
  · simpa [h] using (traceSubmodule R M).zero_mem
  let : IsDedekindDomain (integralClosure R K) :=
    dedekind_normalization_of_nonzero_conductor R K c hc h
  let : IsFractionRing (integralClosure R K) K :=
    integralClosure.isFractionRing_of_finite_extension K K
  obtain ⟨f,m,hm⟩ := exists_nonzero_functional R M
  let g := (Algebra.linearMap R (integralClosure R K)).comp f
  have hg : g m ≠ 0 := by
    intro hz
    apply hm
    apply IsFractionRing.injective R K
    have hz' := congrArg (fun z : integralClosure R K => (z : K)) hz
    simpa [g] using hz'
  exact conductor_le_trace_of_nonzero_functional R K M (integralClosure R K) g m hg hc

def torsionFreeTraceFamily : Set (Submodule R R) :=
  {I | ∃ (N : Type w) (A : AddCommGroup N) (B : Module R N),
    Module.Finite R N ∧ Module.IsTorsionFree R N ∧ Nontrivial N ∧
      I = traceSubmodule R N}

theorem torsionFree_trace_eq_normalizationConductor :
    sInf (torsionFreeTraceFamily.{u,w} R) =
      overringConductor R K (integralClosure R K) := by
  apply traceFamily_eq_conductor
  · intro x
    exact ⟨Algebra.adjoin R {(x : K)}, inferInstance,inferInstance,
      integral_adjoin_finite R K x, inferInstance,inferInstance,rfl⟩
  · intro I hI
    rcases hI with ⟨N,A,B,hfin,htf,hnt,rfl⟩
    let := A
    let := B
    let := hfin
    let := htf
    let := hnt
    exact conductor_le_trace_torsionFree R K N
#print axioms conductor_le_trace_torsionFree
#print axioms torsionFree_trace_eq_normalizationConductor
end WeaverTrace



