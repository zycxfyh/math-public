import ProfileSaturationAsymptotic
import ProfileSaturationBinary

open SimpleGraph
open SparsePartition.RealPower

#check saturated_maximum
#check saturated_threshold
#check all_k_ceiling
#check unit_phase_crossing
#check saturated_normalized_bound
#check saturated_integer
#check saturatedFast_correct
#check bracketSearch_steps

#print axioms mod_mass
#print axioms complement_mass
#print axioms candidate_single
#print axioms low_unit_candidate
#print axioms lowCandidate_rate_lower
#print axioms small_shore_lower
#print axioms rho_deriv
#print axioms rho_no_valley
#print axioms endpoint_rate_bound
#print axioms unit_phase_rate
#print axioms center_phase_rate
#print axioms center_upper
#print axioms maxValue_of_bounds
#print axioms unit_saturation
#print axioms central_maximum
#print axioms saturated_maximum
#print axioms low_power_phase
#print axioms after_center_antitone
#print axioms unit_phase_crossing
#print axioms saturatedNat_cast
#print axioms saturated_integer
#print axioms all_k_ceiling
#print axioms saturated_ceiling_iff
#print axioms ceiling_threshold_iff
#print axioms saturated_threshold
#print axioms near_end_ratio
#print axioms saturated_quantitative
#print axioms errorQuota_spec
#print axioms saturated_sqrt_bound
#print axioms saturated_normalized_bound
#print axioms bracketSearch_spec
#print axioms bracketSearch_steps
#print axioms saturatedFast_correct

/-- Fresh consumer: the executable integer algorithm returns precisely
    the powered maximum, and its real root is the original native norm. -/
theorem saturated_fast_original_norm {k m p : ℕ} (hk : 1≤k) (hm : 2≤m)
    (hcap : m≤k+2) (hp : 1≤p) :
    (∀ a≤k*m,∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G ≤ completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        ∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,SparsePartition.balanced m q ∧
          graphNorm (p:ℝ) G q≤(saturatedFast p m:ℝ)^(1/(p:ℝ))) ∧
    ∃ a≤k*m,
        (∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,SparsePartition.balanced m q ∧
          graphNorm (p:ℝ) (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q=(saturatedFast p m:ℝ)^(1/(p:ℝ))) ∧
        ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k,SparsePartition.balanced m q →
          (saturatedFast p m:ℝ)^(1/(p:ℝ))≤graphNorm (p:ℝ) (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q := by
  have hn := (saturated_integer hk hm hcap hp).trans (saturatedFast_correct hp hm)
  have hc := maximumNat_cast p k m (by omega)
  rw [hn] at hc
  change maximumValue (p:ℝ) k m=some (saturatedFast p m:ℝ) at hc
  obtain ⟨C,hC,_,hu,hl⟩ := original_norm_maximum (k:=k) (m:=m) (by omega) (p:=(p:ℝ)) (by exact_mod_cast hp)
  have he := Option.some.inj (hC.symm.trans hc)
  subst C
  exact ⟨hu,hl⟩

/-- Noninteger example directly uses the fully real theorem. -/
theorem fractional_saturation :
    maximumValue (3/2:ℝ) 8 10 = saturatedMaximum (3/2:ℝ) 10 :=
  saturated_maximum (by decide) (by decide) (by decide) (by norm_num)

/-- Negative control: the unit-rate branch is *not* an implicit
    assumption in the unconditional theorem, even at p=2. -/
theorem unit_rate_false_m4 : ¬ LowRate 4 (2:ℝ) (unitRate 4 2) := by
  intro h
  have hh := h 2 (by decide)
  norm_num [unitRate,F,g,Real.rpow_two] at hh

theorem ceiling_without_unit_rate : maximumNat 2 2 4=some 16 := by
  rw [saturated_integer (by decide) (by decide) (by decide) (by decide)]
  decide

theorem normalized_concrete_bound :
    ∃ C, maximumValue 2 254 256=some C ∧
      1-1/(2:ℝ)≤C/((255:ℝ)*unitRate 256 2) ∧ C/((255:ℝ)*unitRate 256 2)≤1 := by
  simpa only [show (256-1:ℕ)=255 by decide,Nat.cast_ofNat] using
    saturated_normalized_bound (k:=254) (m:=256) (D:=2) (p:=2)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem actual_fast_value_new : saturatedFast 3 12=11979 := Option.some.inj
  ((saturatedFast_correct (p:=3) (m:=12) (by decide) (by decide)).symm.trans (by decide))

#print axioms saturated_fast_original_norm
#print axioms fractional_saturation
#print axioms unit_rate_false_m4
#print axioms ceiling_without_unit_rate
#print axioms normalized_concrete_bound
#print axioms actual_fast_value_new

#eval saturatedFast 3 12
#eval bracketSearch (satPred 3 12) 6 12
