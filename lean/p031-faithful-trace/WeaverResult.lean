import DepthBridge
namespace WeaverTrace
universe u w
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
variable [Small.{w} R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]

def faithfulMCMTraceFamily : Set (Submodule R R) :=
  {I | ∃ (N : Type w) (A : AddCommGroup N) (B : Module R N),
    Module.Finite R N ∧ FaithfulSMul R N ∧
      IsLocalRing.depth (ModuleCat.of R N) = 1 ∧ I = traceSubmodule R N}

theorem faithfulMCM_eq_torsionFree_family [Ring.DimensionLEOne R]
    (hmax : IsLocalRing.maximalIdeal R ≠ ⊥) :
    faithfulMCMTraceFamily.{u,w} R = torsionFreeTraceFamily.{u,w} R := by
  ext I
  constructor
  · rintro ⟨N,A,B,hfin,hf,hd,rfl⟩
    let := A
    let := B
    let := hfin
    let := hf
    have hnt : Nontrivial N := by
      by_contra! h
      let : Subsingleton N := h
      exact zero_ne_one (FaithfulSMul.eq_of_smul_eq_smul (fun x : N => Subsingleton.elim
        ((0 : R) • x) ((1 : R) • x)))
    let := hnt
    exact ⟨N,A,B,hfin,(depth_one_iff_torsionFree R N hmax).mp hd,hnt,rfl⟩
  · rintro ⟨N,A,B,hfin,htf,hnt,rfl⟩
    let := A
    let := B
    let := hfin
    let := htf
    let := hnt
    have hf : FaithfulSMul R N := by
      constructor
      intro a b hab
      by_contra hne
      obtain ⟨x,hx⟩ := exists_ne (0 : N)
      have hz : (a-b) • x = 0 := by rw [sub_smul, hab x, sub_self]
      exact hx ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
    exact ⟨N,A,B,hfin,hf,(depth_one_iff_torsionFree R N hmax).mpr htf,rfl⟩

/-- Weaver Question 5.1: for a one-dimensional Noetherian local domain
all finite faithful maximal Cohen--Macaulay module traces intersect in its conductor. -/
theorem weaver_question_5_1 (hdim : ringKrullDim R = 1) :
    sInf (faithfulMCMTraceFamily.{u,w} R) =
      overringConductor R K (integralClosure R K) := by
  let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [hdim])
  let : Ring.DimensionLEOne R :=
    ⟨fun h hp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ h hp⟩
  have hmax : IsLocalRing.maximalIdeal R ≠ ⊥ := by
    intro he
    have h0 : Ring.KrullDimLE 0 R := Ring.krullDimLE_zero_iff.mpr (fun I hp => by
      have hI : I = ⊥ := le_antisymm (he ▸ IsLocalRing.le_maximalIdeal hp.ne_top) bot_le
      rw [hI, ← he]
      infer_instance)
    have hh := Ring.krullDimLE_iff.mp h0
    rw [hdim] at hh
    exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) (by simpa using hh)
  rw [faithfulMCM_eq_torsionFree_family R hmax]
  exact torsionFree_trace_eq_normalizationConductor R K
#print axioms faithfulMCM_eq_torsionFree_family
#print axioms weaver_question_5_1
end WeaverTrace



