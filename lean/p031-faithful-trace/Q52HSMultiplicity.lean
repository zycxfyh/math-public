import Q52OriginalBridge
namespace WeaverTrace
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]

/-- The natural-valued constant of the actual m-adic Hilbert--Samuel
    function, i.e. its multiplicity for finite-length cyclic quotients.
    This relation does not assert that positive-dimensional modules have
    a constant Hilbert--Samuel function. -/
def isHSConstant (I : Ideal R) (e : ℕ) : Prop :=
  ∃ n : ℕ, ∀ k ≥ n, quotientHS R I k = (e : ℕ∞)

theorem hsConstant_iff_colength (hdim : ringKrullDim R = 1)
    (I : Ideal R) (hi : I ∈ paperTraceFamily R) (e : ℕ) :
    isHSConstant R I e ↔ colength R I = (e : ℕ∞) := by
  obtain ⟨_,n,hn⟩ := q52_all_trace_colengths_and_HS_finite R hdim I hi
  constructor
  · rintro ⟨n',hn'⟩
    exact (hn (max n n') (le_max_left _ _)).symm.trans
      (hn' (max n n') (le_max_right _ _))
  · intro he
    exact ⟨n,fun k hk => (hn k hk).trans he⟩

theorem hsConstant_exists_unique (hdim : ringKrullDim R = 1)
    (I : Ideal R) (hi : I ∈ paperTraceFamily R) :
    ∃! e : ℕ, isHSConstant R I e := by
  obtain ⟨e,he⟩ := ENat.ne_top_iff_exists.mp
    (q52_all_trace_colengths_and_HS_finite R hdim I hi).1
  refine ⟨e,(hsConstant_iff_colength R hdim I hi e).mpr he.symm,?_⟩
  intro d hd
  have hh := (hsConstant_iff_colength R hdim I hi d).mp hd
  exact_mod_cast hh.symm.trans he.symm

def q52HSValues : Set ℕ :=
  {e | ∃ I ∈ paperTraceFamily R, isHSConstant R I e}

theorem q52_HS_max_attained_by_ftr (hdim : ringKrullDim R = 1)
    (hfin : Module.Finite R (normalization R)) :
    ∃ e : ℕ, IsGreatest (q52HSValues R) e ∧
      isHSConstant R (sInf (paperTraceFamily R)) e := by
  have hc := (q52_conductor_is_trace_iff_finite_normalization R hdim).mpr hfin
  obtain ⟨e,he,_⟩ := hsConstant_exists_unique R hdim _ hc
  have hcEq := (hsConstant_iff_colength R hdim _ hc e).mp he
  refine ⟨e,⟨⟨conductor R,hc,he⟩,?_⟩,?_⟩
  · rintro n ⟨I,hi,hn⟩
    have hnEq := (hsConstant_iff_colength R hdim I hi n).mp hn
    have hmax := (q52_max_achieved_by_faithful_trace R hdim hfin).2
      ⟨I,hi,rfl⟩
    rw [original_weaver_question_5_1 R hdim] at hmax
    change colength R I ≤ colength R (conductor R) at hmax
    rw [hcEq,hnEq] at hmax
    exact_mod_cast hmax
  · rwa [original_weaver_question_5_1 R hdim]

theorem q52_HS_unbounded (hdim : ringKrullDim R = 1)
    (hnfin : ¬ Module.Finite R (normalization R)) :
    ∀ n : ℕ, ∃ e ∈ q52HSValues R, n < e := by
  intro n
  obtain ⟨I,hi,hlt⟩ := q52_unbounded_of_nonfinite_normalization R hdim hnfin n
  obtain ⟨e,he,_⟩ := hsConstant_exists_unique R hdim I hi
  have heq := (hsConstant_iff_colength R hdim I hi e).mp he
  rw [heq] at hlt
  exact ⟨e,⟨I,hi,he⟩,by exact_mod_cast hlt⟩

/-- Exact one-dimensional answer to Q5.2 in natural multiplicity values.
    A maximum exists and is attained by faithful trace iff the
    normalization is finite. Otherwise the set of finite multiplicities
    is unbounded. No assertion about dimensions greater than one. -/
theorem q52_one_dimensional_HS_dichotomy (hdim : ringKrullDim R = 1) :
    ((∃ e : ℕ, IsGreatest (q52HSValues R) e) ↔ Module.Finite R (normalization R)) ∧
    (Module.Finite R (normalization R) →
      ∃ e : ℕ, IsGreatest (q52HSValues R) e ∧
        isHSConstant R (sInf (paperTraceFamily R)) e) ∧
    (¬ Module.Finite R (normalization R) → ∀ n : ℕ, ∃ e ∈ q52HSValues R, n < e) := by
  refine ⟨⟨?_,?_⟩,q52_HS_max_attained_by_ftr R hdim,q52_HS_unbounded R hdim⟩
  · rintro ⟨e,he⟩
    by_contra h
    obtain ⟨e',he',hlt⟩ := q52_HS_unbounded R hdim h e
    exact (not_lt_of_ge (he.2 he')) hlt
  · intro h
    obtain ⟨e,he,_⟩ := q52_HS_max_attained_by_ftr R hdim h
    exact ⟨e,he⟩

/-- Unboundedness in the non-finite case already occurs among finite
    monogenic normalization overrings, rather than requiring all modules. -/
theorem q52_monogenic_unbounded (hdim : ringKrullDim R = 1)
    (hnfin : ¬ Module.Finite R (normalization R)) :
    ∀ n : ℕ, ∃ x : normalization R,
      (n : ℕ∞) < colength R (traceSubmodule R (Algebra.adjoin R {(x : FractionRing R)})) := by
  intro n
  by_contra! h
  have hc : conductor R = ⊥ := by
    by_contra hc
    exact hnfin ((normalization_finite_iff_conductor_nonzero R).mpr hc)
  have hm : IsLocalRing.maximalIdeal R ^ n ≤ monoTrace R (FractionRing R) :=
    le_iInf (fun x => maximalIdeal_pow_le_of_colength_le R _ n (h x))
  rw [monoTrace_eq_normalizationConductor] at hm
  change IsLocalRing.maximalIdeal R ^ n ≤ conductor R at hm
  rw [hc] at hm
  exact maximalIdeal_pow_ne_bot R (dim_one_data R hdim).2 n (le_antisymm hm bot_le)
#print axioms q52_one_dimensional_HS_dichotomy
#print axioms hsConstant_exists_unique
#print axioms q52_monogenic_unbounded
end WeaverTrace

