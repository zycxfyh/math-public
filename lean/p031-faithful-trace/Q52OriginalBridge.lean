import Q52Result
namespace WeaverTrace
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]

/-- This is the usual Hilbert--Samuel length function of the actual cyclic
    module R/I, not just a similarly named quantity on ideal sums. -/
theorem quotientHS_eq_actual_module_quotient (I : Ideal R) (n : ℕ) :
    quotientHS R I n =
      Module.length R ((R ⧸ I) ⧸ (IsLocalRing.maximalIdeal R ^ (n+1) •
        (⊤ : Submodule R (R ⧸ I)))) := by
  let J : Ideal R := IsLocalRing.maximalIdeal R ^ (n+1)
  have he : Submodule.map (I : Submodule R R).mkQ (J : Submodule R R) =
      J • (⊤ : Submodule R (R ⧸ I)) := by
    have hJ : J • (⊤ : Submodule R R) = J := by
      change J • (⊤ : Ideal R) = J
      rw [Ideal.smul_eq_mul, ← Ideal.one_eq_top, mul_one]
    calc
      _ = Submodule.map (I : Submodule R R).mkQ (J • (⊤ : Submodule R R)) := congrArg _ hJ.symm
      _ = _ := by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  change Module.length R (R ⧸ (I ⊔ J : Ideal R)) =
    Module.length R ((R ⧸ I) ⧸ (J • (⊤ : Submodule R (R ⧸ I))))
  rw [← he]
  exact (Submodule.quotientQuotientEquivQuotientSup (I : Submodule R R)
    (J : Submodule R R)).length_eq.symm

theorem q52_no_greatest_of_nonfinite_normalization (hdim : ringKrullDim R = 1)
    (hnfin : ¬ Module.Finite R (normalization R)) :
    ¬ ∃ e, IsGreatest (colength R '' paperTraceFamily R) e := by
  rintro ⟨e,he⟩
  obtain ⟨I,hi,rfl⟩ := he.1
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp
    (q52_all_trace_colengths_and_HS_finite R hdim I hi).1
  obtain ⟨J,hJ,hgt⟩ := q52_unbounded_of_nonfinite_normalization R hdim hnfin n
  have hle := he.2 ⟨J,hJ,rfl⟩
  rw [← hn] at hle
  exact (not_lt_of_ge hle) hgt

theorem q52_greatest_exists_iff_finite_normalization (hdim : ringKrullDim R = 1) :
    (∃ e, IsGreatest (colength R '' paperTraceFamily R) e) ↔
      Module.Finite R (normalization R) := by
  constructor
  · intro h
    by_contra hn
    exact q52_no_greatest_of_nonfinite_normalization R hdim hn h
  · intro h
    exact ⟨_,q52_max_achieved_by_faithful_trace R hdim h⟩

/-- Guard: the zero ideal quotient does not have finite R-length in
    dimension one. This length must not be called its HS multiplicity. -/
theorem q52_zero_ideal_colength_top (hdim : ringKrullDim R = 1) :
    colength R ⊥ = ⊤ := by
  by_contra h
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp h
  have hh : colength R ⊥ ≤ (n : ℕ∞) := le_of_eq hn.symm
  have hz := maximalIdeal_pow_le_of_colength_le R ⊥ n hh
  exact maximalIdeal_pow_ne_bot R (dim_one_data R hdim).2 n
    (le_antisymm hz bot_le)

/-- Zero module convention: when I=R, the quotient length and its
    Hilbert--Samuel length function are identically zero. -/
theorem q52_unit_ideal_colength_zero : colength R ⊤ = 0 := by
  exact Module.length_eq_zero

theorem q52_unit_ideal_HS_zero (n : ℕ) : quotientHS R ⊤ n = 0 := by
  unfold quotientHS
  rw [top_sup_eq,q52_unit_ideal_colength_zero]
#print axioms quotientHS_eq_actual_module_quotient
#print axioms q52_greatest_exists_iff_finite_normalization
#print axioms q52_zero_ideal_colength_top
#print axioms q52_unit_ideal_HS_zero
end WeaverTrace


