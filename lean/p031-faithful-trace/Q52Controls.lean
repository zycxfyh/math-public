import Q52HSMultiplicity
namespace WeaverTrace
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]

/-- Guard against extending the degree-zero interpretation to R itself.
    In dimension one the actual m-adic Hilbert--Samuel function of R
    is not eventually constant. No claim that e(R) is infinite. -/
theorem q52_zero_ideal_has_no_HS_constant (hdim : ringKrullDim R = 1) (e : ℕ) :
    ¬ isHSConstant R ⊥ e := by
  rintro ⟨n,hn⟩
  let k := max n e
  have hlen := hn k (le_max_left _ _)
  have he : colength R (IsLocalRing.maximalIdeal R ^ (k+1)) = (e : ℕ∞) := by
    simpa only [quotientHS,bot_sup_eq] using hlen
  have hp := maximalIdeal_pow_le_of_colength_le R _ e (le_of_eq he)
  have hpe : IsLocalRing.maximalIdeal R ^ e ≤ IsLocalRing.maximalIdeal R ^ (e+1) :=
    hp.trans (Ideal.pow_le_pow_right (Nat.succ_le_succ (le_max_right n e)))
  have hsmul : (IsLocalRing.maximalIdeal R ^ e : Submodule R R) ≤
      IsLocalRing.maximalIdeal R • (IsLocalRing.maximalIdeal R ^ e : Submodule R R) := by
    rw [Ideal.smul_eq_mul, ← pow_succ']
    exact hpe
  have hzero : (IsLocalRing.maximalIdeal R ^ e : Submodule R R) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ (IsNoetherian.noetherian _) hsmul
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  exact maximalIdeal_pow_ne_bot R (dim_one_data R hdim).2 e hzero

theorem q52_ftr_no_HS_constant_if_nonfinite (hdim : ringKrullDim R = 1)
    (hnfin : ¬ Module.Finite R (normalization R)) (e : ℕ) :
    ¬ isHSConstant R (sInf (paperTraceFamily R)) e := by
  have hc : conductor R = ⊥ := by
    by_contra hc
    exact hnfin ((normalization_finite_iff_conductor_nonzero R).mpr hc)
  rw [original_weaver_question_5_1 R hdim]
  change ¬ isHSConstant R (conductor R) e
  rw [hc]
  exact q52_zero_ideal_has_no_HS_constant R hdim e
#print axioms q52_zero_ideal_has_no_HS_constant
#print axioms q52_ftr_no_HS_constant_if_nonfinite
end WeaverTrace

