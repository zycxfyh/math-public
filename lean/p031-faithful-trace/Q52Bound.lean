import Q52Colength
namespace WeaverTrace
universe u v
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
variable (M : Type v) [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]

/-- The maximal ideal annihilates any finite-length submodule after at
    most as many iterations as its length. No bound is inferred from
    a top-valued ENat length. -/
theorem pow_smul_eq_bot_of_height_le (n : ℕ) (N : Submodule R M)
    (h : Order.height N ≤ (n : ℕ∞)) :
    IsLocalRing.maximalIdeal R ^ n • N = ⊥ := by
  induction n generalizing N with
  | zero =>
    have hN : N = ⊥ := by
      by_contra hne
      have hlt := Submodule.height_strictMono (bot_lt_iff_ne_bot.mpr hne)
      rw [Order.height_bot] at hlt
      exact (not_lt_of_ge (by simpa using h)) hlt
    simp [hN]
  | succ n ih =>
    by_cases hN : N = ⊥
    · simp [hN]
    let L := IsLocalRing.maximalIdeal R • N
    have hlt : L < N := by
      apply lt_of_le_of_ne Submodule.smul_le_right
      intro he
      have hn := Submodule.eq_bot_of_le_smul_of_le_jacobson
        (IsLocalRing.maximalIdeal R) N (IsNoetherian.noetherian N)
        he.ge (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
      exact hN hn
    have hheight := Submodule.height_strictMono hlt
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (Submodule.height_lt_top L).ne
    have hkn : k < n+1 := by
      have hh := hheight.trans_le h
      rw [← hk] at hh
      exact_mod_cast hh
    have hh : Order.height L ≤ (n : ℕ∞) := by
      rw [← hk]
      exact_mod_cast Nat.le_of_lt_succ hkn
    rw [pow_succ,Submodule.mul_smul]
    exact ih L hh

/-- Exact finite colength n entails containment of m^n. -/
theorem maximalIdeal_pow_le_of_colength_le (I : Ideal R) (n : ℕ)
    (h : colength R I ≤ (n : ℕ∞)) :
    IsLocalRing.maximalIdeal R ^ n ≤ I := by
  have hfinite : IsFiniteLength R (R ⧸ I) :=
    Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) h)
  have hboth := isFiniteLength_iff_isNoetherian_isArtinian.mp hfinite
  let : IsNoetherian R (R ⧸ I) := hboth.1
  let : IsArtinian R (R ⧸ I) := hboth.2
  have ht : Order.height (⊤ : Submodule R (R ⧸ I)) ≤ (n : ℕ∞) := by
    rw [← Module.length_eq_height]
    exact h
  have hkill := pow_smul_eq_bot_of_height_le R (R ⧸ I) n ⊤ ht
  intro a ha
  have hz := Submodule.smul_mem_smul (M := R ⧸ I) ha (show (1 : R ⧸ I) ∈
    (⊤ : Submodule R (R ⧸ I)) from trivial)
  rw [hkill] at hz
  have hz0 : a • (1 : R ⧸ I) = 0 := hz
  rw [Algebra.smul_def,mul_one] at hz0
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz0

theorem maximalIdeal_pow_ne_bot (hmax : IsLocalRing.maximalIdeal R ≠ ⊥) (n : ℕ) :
    IsLocalRing.maximalIdeal R ^ n ≠ ⊥ := by
  obtain ⟨a,ha,ha0⟩ : ∃ a : R, a ∈ IsLocalRing.maximalIdeal R ∧ a ≠ 0 := by
    by_contra! h
    exact hmax (le_antisymm (fun a ha => by simp [h a ha]) bot_le)
  intro he
  have hm := Ideal.pow_mem_pow ha n
  rw [he] at hm
  exact pow_ne_zero n ha0 (by simpa using hm)
#print axioms maximalIdeal_pow_le_of_colength_le
#print axioms maximalIdeal_pow_ne_bot
end WeaverTrace


