import ProfileK3LargeSix

namespace SparsePartition.RealPower
noncomputable section

lemma outer_uniform_upper {p : ℝ} {m a : ℕ} (hp : 6≤p) (hm : 8≤m)
    (ha : a≤3*(m/4)) :
    threeOuterScore p m a≤partScale p m*(F 1 p (sigmaSix p)+3*p/m) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have haa : a≤m := by omega
  obtain ⟨hσ,hσ'⟩ := sigmaSix_bounds hp
  have hσ0 : 0<sigmaSix p := by linarith [show half=(1:ℝ)/2 from rfl]
  have hσhalf : (1:ℝ)/2<sigmaSix p := hσ
  have hinv : 0<p/(m:ℝ) := div_pos (by linarith) hmR
  unfold threeOuterScore
  by_cases h : (a:ℝ)/m≤sigmaSix p
  · apply (min_le_left _ _).trans
    let d := a/3
    let e := a%3
    have hd : d≤m/4 := by dsimp [d]; omega
    have he : e<3 := Nat.mod_lt _ (by decide)
    have hd1 : d+1≤m := by omega
    have hD : (d:ℝ)/m≤sigmaSix p/3 := by
      have hmass : (3:ℝ)*d≤a := by exact_mod_cast (show 3*d≤a by dsimp [d]; omega)
      have hmass' := (div_le_div_iff_of_pos_right hmR).mpr hmass
      have heq : (3*(d:ℝ))/m=3*((d:ℝ)/m) := by ring
      rw [heq] at hmass'
      linarith
    have hD' : ((d:ℝ)+1)/m≤sigmaSix p/3+1/m := by
      have heq : ((d:ℝ)+1)/m=(d:ℝ)/m+1/m := by ring
      rw [heq]
      linarith
    have hcost (x : ℕ) (hx : x≤m) (hh : (x:ℝ)/m≤sigmaSix p/3+1/m) :
        F 1 p ((x:ℝ)/m)≤F 1 p (sigmaSix p/3)+p/m := by
      by_cases hlt : (x:ℝ)/m≤sigmaSix p/3
      · rcases eq_or_lt_of_le hlt with hEq|hLt
        · rw [hEq]; linarith
        · have hg := low_strict (m:=1) (show 1≤p by linarith) (by positivity : 0≤(x:ℝ)/m)
            hLt (by linarith : 2*(sigmaSix p/3)≤1)
          linarith
      · have hh' := unit_cost_lipschitz hp (x:=(x:ℝ)/m) (y:=sigmaSix p/3)
          (by positivity) ((div_le_iff₀ hmR).mpr (by simpa using (show (x:ℝ)≤m by exact_mod_cast hx)))
          (by linarith) (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr (by linarith))] at hh'
        have hmul := mul_le_mul_of_nonneg_left
          (show (x:ℝ)/m-sigmaSix p/3≤1/m by linarith) (show 0≤p by linarith)
        simp only [div_eq_mul_inv] at hh' hmul ⊢
        linarith only [hh',hmul]
    have hL := hcost d (by omega) (by linarith [one_div_pos.mpr hmR])
    have hR := hcost (d+1) hd1 (by push_cast; exact hD')
    have hsum : ((3-e:ℕ):ℝ)*F 1 p ((d:ℝ)/m) + (e:ℝ)*F 1 p (((d+1:ℕ):ℝ)/m)
        ≤ 3*F 1 p (sigmaSix p/3)+3*p/m := by
      have hl := mul_le_mul_of_nonneg_left hL (show 0≤((3-e:ℕ):ℝ) by positivity)
      have hr := mul_le_mul_of_nonneg_left hR (show 0≤(e:ℝ) by positivity)
      rw [Nat.cast_sub he.le] at hl ⊢
      norm_num only [Nat.cast_ofNat] at hl ⊢
      simp only [div_eq_mul_inv] at hl hr ⊢
      linarith only [hl,hr]
    rw [←sigmaSix_balance hp] at hsum
    change ((3-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p ((d:ℝ)+1)≤_
    rw [←Nat.cast_one,←Nat.cast_add,normalized_cost (by omega : 0<m) (show d≤m by omega),
      normalized_cost (by omega : 0<m) hd1]
    have hmul := mul_le_mul_of_nonneg_left hsum (partScale_pos (p:=p) (show 0<m by omega)).le
    linarith only [hmul]
  · apply (min_le_right _ _).trans
    rw [normalized_cost (by omega : 0<m) haa]
    apply mul_le_mul_of_nonneg_left _ (partScale_pos (p:=p) (show 0<m by omega)).le
    have hR : (a:ℝ)/m≤1 := (div_le_iff₀ hmR).mpr (by simpa using (show (a:ℝ)≤m by exact_mod_cast haa))
    have hg : g 1 ((a:ℝ)/m)≤g 1 (sigmaSix p) := by
      have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0≤(a:ℝ)/m-sigmaSix p by linarith)
        (show 1-(a:ℝ)/m-sigmaSix p≤0 by linarith)
      unfold g
      nlinarith only [hprod]
    have hpow := Real.rpow_le_rpow (g_nonneg_norm (by positivity) hR) hg (show 0≤p by linarith)
    change F 1 p ((a:ℝ)/m)≤F 1 p (sigmaSix p) at hpow
    have hh : 0≤3*p/m := by positivity
    linarith

-- Exact uniform finite error; no reliance on executable real comparisons.
theorem three_large_normalized {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 8≤m)
    (hsize : 1≤(quarter-sigmaSix p/3)*(m:ℝ))
    (hgap : 5*p/m≤F 1 p (sigmaSix p)-2*F 1 p quarter) :
    ∃ C, maximumValue p 3 m=some C ∧
      F 1 p (sigmaSix p)-3*p/m≤C/partScale p m ∧
      C/partScale p m≤F 1 p (sigmaSix p)+3*p/m := by
  obtain ⟨j,hj0,hj,ht,hn,hC⟩ := three_large_exact hp hm hsize hgap
  let C := threeCrossMaximum p m j
  have hscale := partScale_pos (p:=p) (show 0<m by omega)
  refine ⟨C,hC,?_,?_⟩
  · obtain ⟨a,ha,hA⟩ := outer_floor_witness hp (show 0<m by omega)
    apply (le_div_iff₀ hscale).mpr
    have hcov := crossing_controls_every_outer hp (show 0<m by omega) hj0 hj ht hn ha
    linarith only [hA,hcov]
  · apply (div_le_iff₀ hscale).mpr
    have h1 := outer_uniform_upper hp hm hj
    have h2 := outer_uniform_upper hp hm (min_le_right (j+1) (3*(m/4)))
    have hU : C≤partScale p m*(F 1 p (sigmaSix p)+3*p/m) := max_le h1 h2
    linarith only [hU]

theorem three_high_power_asymptotic {p ε : ℝ} (hp : 6≤p) (hε : 0<ε) :
    ∃ N : ℕ, ∀ m≥N, ∃ C,maximumValue p 3 m=some C ∧
      |C/partScale p m-F 1 p (sigmaSix p)|<ε := by
  let L := quarter-sigmaSix p/3
  let G := F 1 p (sigmaSix p)-2*F 1 p quarter
  have hL : 0<L := by unfold L quarter; have := (sigmaSix_bounds hp).2; linarith
  have hG : 0<G := sub_pos.mpr (sigmaSix_strict_gap hp)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (8:ℝ) (1/L)) (max (5*p/G) (3*p/ε)))
  refine ⟨N,?_⟩
  intro m hm
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have h0 : 8<(m:ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt (hN.trans_le hmR))
  have hm8 : 8≤m := by exact_mod_cast h0.le
  have hpos : 0<(m:ℝ) := by linarith
  have hsize : 1≤L*(m:ℝ) := by
    have hh : 1/L<(m:ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt (hN.trans_le hmR))
    have hh' := (div_lt_iff₀ hL).mp hh
    linarith
  have hgap : 5*p/m≤G := by
    apply (div_le_iff₀ hpos).mpr
    have hh : 5*p/G<(m:ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (hN.trans_le hmR))
    exact (by have hh' := (div_lt_iff₀ hG).mp hh; linarith)
  have hsmall : 3*p/m<ε := by
    apply (div_lt_iff₀ hpos).mpr
    have hh : 3*p/ε<(m:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (hN.trans_le hmR))
    have hh' := (div_lt_iff₀ hε).mp hh
    linarith
  obtain ⟨C,hC,hl,hu⟩ := three_large_normalized hp hm8 hsize hgap
  exact ⟨C,hC,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

#print axioms three_large_normalized
#print axioms three_high_power_asymptotic
end
end SparsePartition.RealPower
