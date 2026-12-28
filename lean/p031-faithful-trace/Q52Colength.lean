import OriginalWeaver
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki
namespace WeaverTrace
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [Ring.DimensionLEOne R]

noncomputable def colength (I : Ideal R) : ℕ∞ := Module.length R (R ⧸ I)

theorem colength_antitone : Antitone (colength R) := by
  intro I J hij
  exact Module.length_le_of_surjective (Submodule.factor hij) (Submodule.factor_surjective hij)

theorem colength_finite_of_nonzero (I : Ideal R) (hi : I ≠ ⊥) :
    colength R I ≠ ⊤ := by
  have hdim : Ring.KrullDimLE 0 (R ⧸ I) :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
      (fun J hJ => hJ.1.1.isMaximal (ne_bot_of_le_ne_bot hi hJ.1.2))
  let : Ring.KrullDimLE 0 (R ⧸ I) := hdim
  let : IsNoetherianRing (R ⧸ I) := isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : IsArtinianRing (R ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let : IsArtinian R (R ⧸ I) := isArtinian_of_surjective_algebraMap
    (Ideal.Quotient.mk_surjective (I := I))
  exact Module.length_ne_top

theorem maximalIdeal_pow_le_nonzero (I : Ideal R) (hi : I ≠ ⊥) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ I := by
  obtain ⟨a,ha,ha0⟩ : ∃ a : R, a ∈ I ∧ a ≠ 0 := by
    by_contra! h
    exact hi (le_antisymm (fun a ha => by simp [h a ha]) bot_le)
  have hle : IsLocalRing.maximalIdeal R ≤ I.radical :=
    (maximalIdeal_le_radical_span_nonzero R ha0).trans
      (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem I).mpr ha))
  obtain ⟨n,hn⟩ := I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing
  exact ⟨n,(pow_le_pow_left hle n).trans hn⟩

/-- The m-adic Hilbert--Samuel function of the cyclic quotient R/I,
    indexed as length of M/m^(n+1)M. -/
noncomputable def quotientHS (I : Ideal R) (n : ℕ) : ℕ∞ :=
  colength R (I ⊔ IsLocalRing.maximalIdeal R ^ (n+1))

/-- For a nonzero ideal in dimension one, this actual Hilbert--Samuel
    function is eventually the finite constant length(R/I). Hence its
    degree-zero leading multiplicity is precisely that colength. -/
theorem quotientHS_eventually_colength (I : Ideal R) (hi : I ≠ ⊥) :
    colength R I ≠ ⊤ ∧ ∃ n : ℕ, ∀ k ≥ n, quotientHS R I k = colength R I := by
  obtain ⟨n,hn⟩ := maximalIdeal_pow_le_nonzero R I hi
  refine ⟨colength_finite_of_nonzero R I hi,n,?_⟩
  intro k hk
  unfold quotientHS
  rw [sup_eq_left.mpr ((Ideal.pow_le_pow_right (Nat.le_trans hk (Nat.le_succ k))).trans hn)]

#print axioms colength_finite_of_nonzero
#print axioms quotientHS_eventually_colength
end WeaverTrace


