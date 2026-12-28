import Q52Bound
namespace WeaverTrace
open scoped nonZeroDivisors
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
abbrev normalization := integralClosure R (FractionRing R)
noncomputable abbrev conductor : Ideal R := overringConductor R (FractionRing R) (normalization R)

theorem dim_one_data (hdim : ringKrullDim R = 1) :
    Ring.DimensionLEOne R ∧ IsLocalRing.maximalIdeal R ≠ ⊥ := by
  let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [hdim])
  refine ⟨⟨fun h hp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ h hp⟩,?_⟩
  intro he
  have h0 : Ring.KrullDimLE 0 R := Ring.krullDimLE_zero_iff.mpr (fun I hp => by
    have hI : I = ⊥ := le_antisymm (he ▸ IsLocalRing.le_maximalIdeal hp.ne_top) bot_le
    rw [hI, ← he]
    infer_instance)
  have hh := Ring.krullDimLE_iff.mp h0
  rw [hdim] at hh
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) (by simpa using hh)

theorem trace_nonzero_of_finite_torsionFree (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] [Nontrivial M] :
    traceSubmodule R M ≠ ⊥ := by
  obtain ⟨f,m,hm⟩ := exists_nonzero_functional R M
  intro h
  have hmem : f m ∈ traceSubmodule R M := (le_iSup
    (fun f : M →ₗ[R] R => LinearMap.range f) f) ⟨m,rfl⟩
  rw [h] at hmem
  exact hm (by simpa using hmem)

theorem normalization_finite_iff_conductor_nonzero :
    Module.Finite R (normalization R) ↔ conductor R ≠ ⊥ := by
  constructor
  · intro h
    let := h
    change overringConductor R (FractionRing R) (normalization R) ≠ ⊥
    rw [← traceSubmodule_eq_conductor R (FractionRing R)]
    exact trace_nonzero_of_finite_torsionFree R (normalization R)
  · intro h
    obtain ⟨c,hc,hc0⟩ : ∃ c : R, c ∈ conductor R ∧ c ≠ 0 := by
      by_contra! he
      exact h (le_antisymm (fun a ha => by simp [he a ha]) bot_le)
    exact finite_overring_of_nonzero_conductor R (FractionRing R) (normalization R) c hc hc0

theorem q52_all_traces_nonzero (hdim : ringKrullDim R = 1)
    (I : Ideal R) (hI : I ∈ paperTraceFamily R) : I ≠ ⊥ := by
  obtain ⟨hd,hmax⟩ := dim_one_data R hdim
  let := hd
  rw [paperTraceFamily_eq_faithfulMCM,faithfulMCM_eq_torsionFree_family R hmax] at hI
  rcases hI with ⟨M,A,B,hfin,htf,hnt,rfl⟩
  let := A
  let := B
  let := hfin
  let := htf
  let := hnt
  exact trace_nonzero_of_finite_torsionFree R M

theorem q52_conductor_is_trace_iff_finite_normalization (hdim : ringKrullDim R = 1) :
    conductor R ∈ paperTraceFamily R ↔ Module.Finite R (normalization R) := by
  constructor
  · intro h
    exact (normalization_finite_iff_conductor_nonzero R).mpr
      (q52_all_traces_nonzero R hdim _ h)
  · intro h
    obtain ⟨hd,hmax⟩ := dim_one_data R hdim
    let := hd
    let := h
    rw [paperTraceFamily_eq_faithfulMCM,faithfulMCM_eq_torsionFree_family R hmax]
    change overringConductor R (FractionRing R) (normalization R) ∈ torsionFreeTraceFamily.{u,u} R
    rw [← traceSubmodule_eq_conductor R (FractionRing R)]
    exact ⟨normalization R, inferInstance,inferInstance,h,inferInstance,inferInstance,rfl⟩

theorem q52_all_trace_colengths_and_HS_finite (hdim : ringKrullDim R = 1)
    (I : Ideal R) (hI : I ∈ paperTraceFamily R) :
    colength R I ≠ ⊤ ∧ ∃ n : ℕ, ∀ k ≥ n, quotientHS R I k = colength R I := by
  let : Ring.DimensionLEOne R := (dim_one_data R hdim).1
  exact quotientHS_eventually_colength R I (q52_all_traces_nonzero R hdim I hI)

/-- When the normalization is finite, the faithful trace occurs as a trace
    in the family and its colength is the attained maximum. -/
theorem q52_max_achieved_by_faithful_trace (hdim : ringKrullDim R = 1)
    (hfin : Module.Finite R (normalization R)) :
    IsGreatest (colength R '' paperTraceFamily R)
      (colength R (sInf (paperTraceFamily R))) := by
  rw [original_weaver_question_5_1 R hdim]
  refine ⟨⟨conductor R,(q52_conductor_is_trace_iff_finite_normalization R hdim).mpr hfin,rfl⟩,?_⟩
  rintro n ⟨I,hI,rfl⟩
  let : Ring.DimensionLEOne R := (dim_one_data R hdim).1
  apply colength_antitone R
  have hle : sInf (paperTraceFamily R) ≤ I := sInf_le hI
  rwa [original_weaver_question_5_1 R hdim] at hle

/-- If the normalization is not finite, every individual trace quotient
    has finite colength but those lengths have no finite upper bound. -/
theorem q52_unbounded_of_nonfinite_normalization (hdim : ringKrullDim R = 1)
    (hnfin : ¬ Module.Finite R (normalization R)) :
    ∀ n : ℕ, ∃ I ∈ paperTraceFamily R, (n : ℕ∞) < colength R I := by
  intro n
  by_contra! hb
  have hc : conductor R = ⊥ := by
    by_contra hc
    exact hnfin ((normalization_finite_iff_conductor_nonzero R).mpr hc)
  have hm : IsLocalRing.maximalIdeal R ^ n ≤ sInf (paperTraceFamily R) :=
    le_sInf (fun I hi => maximalIdeal_pow_le_of_colength_le R I n (hb I hi))
  rw [original_weaver_question_5_1 R hdim] at hm
  change IsLocalRing.maximalIdeal R ^ n ≤ conductor R at hm
  rw [hc] at hm
  exact maximalIdeal_pow_ne_bot R (dim_one_data R hdim).2 n (le_antisymm hm bot_le)

theorem q52_finite_bound_iff_finite_normalization (hdim : ringKrullDim R = 1) :
    (∃ n : ℕ, ∀ I ∈ paperTraceFamily R, colength R I ≤ (n : ℕ∞)) ↔
      Module.Finite R (normalization R) := by
  constructor
  · rintro ⟨n,hn⟩
    by_contra h
    obtain ⟨I,hI,hlt⟩ := q52_unbounded_of_nonfinite_normalization R hdim h n
    exact (not_lt_of_ge (hn I hI)) hlt
  · intro h
    have hi := (q52_conductor_is_trace_iff_finite_normalization R hdim).mpr h
    have hc := (q52_all_trace_colengths_and_HS_finite R hdim _ hi).1
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hc
    refine ⟨n,?_⟩
    intro I hi
    have hmax := (q52_max_achieved_by_faithful_trace R hdim h).2
      ⟨I,hi,rfl⟩
    rw [original_weaver_question_5_1 R hdim] at hmax
    simpa only [hn] using hmax
#print axioms q52_finite_bound_iff_finite_normalization
#print axioms q52_max_achieved_by_faithful_trace
#print axioms q52_unbounded_of_nonfinite_normalization
end WeaverTrace



