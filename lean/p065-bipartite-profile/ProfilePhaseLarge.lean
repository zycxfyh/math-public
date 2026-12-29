import ProfilePhaseExact
import ProfilePhaseRatio

namespace SparsePartition.RealPower
noncomputable section
open Set

lemma phase_unit_cost_lipschitz {p x y : ℝ} (hp : 3≤p)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    F 1 p x ≤ F 1 p y + p*|x-y| := by
  have hd (z : ℝ) (hz : 0≤z) (hz' : z≤1) : |D 1 p z|≤p := by
    have hg : 0≤g 1 z := g_nonneg_norm hz hz'
    have hg' : g 1 z≤1 := by unfold g; nlinarith
    have he : g 1 z ^ (p-1)≤1 := by
      have h := Real.rpow_le_rpow hg hg' (show 0≤p-1 by linarith)
      simpa using h
    have ht : |1-2*z|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold D
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤p by linarith),abs_of_nonneg (Real.rpow_nonneg hg _)]
    calc
      _ ≤ 1*p*1 := mul_le_mul (mul_le_mul_of_nonneg_right ht (by linarith)) he
        (Real.rpow_nonneg hg _) (by linarith)
      _ = _ := by ring
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hD := (abs_le.mp (hd z (by linarith [hz.1]) (by linarith [hz.2]))).1
    rw [he] at hD
    have hh := (le_div_iff₀ (sub_pos.mpr h)).mp hD
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    linarith
  · rw [sub_self,abs_zero,mul_zero,add_zero]
  · obtain ⟨z,hz,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hD := (abs_le.mp (hd z (by linarith [hz.1]) (by linarith [hz.2]))).2
    rw [he] at hD
    have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hD
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    linarith

lemma phase_sigma_gate_compare {p s : ℝ} (hp : 3≤p)
    (hs : sigmaSix p≤s) (hs' : s≤1) :
    F 1 p s≤3*F 1 p (s/3) := by
  obtain ⟨hα,hα'⟩ := phase_alpha_bounds hp
  obtain ⟨hσ,_⟩ := phase_sigma_bounds hp
  have hs0 : 0≤s := by linarith [show half=(1:ℝ)/2 from rfl]
  have hden : 0<9-alphaSix p := by linarith
  have he := (div_le_iff₀ hden).mp (show (9-3*alphaSix p)/(9-alphaSix p)≤s from hs)
  have he' : 0≤(alphaSix p*(s/3)*(1-s/3)-s*(1-s)) := by
    have hmul := mul_nonneg hs0 (show 0≤s*(9-alphaSix p)-(9-3*alphaSix p) by linarith)
    nlinarith only [hmul]
  have hg : g 1 s≤alphaSix p*g 1 (s/3) := by unfold g; linarith
  unfold F
  have hh := Real.rpow_le_rpow (g_nonneg_norm hs0 hs') hg (show 0≤p by linarith)
  rw [Real.mul_rpow (by linarith : 0≤alphaSix p) (g_nonneg_norm (by linarith) (by linarith)),
    phase_alpha_pow hp] at hh
  exact hh

lemma phase_outer_floor_witness {p : ℝ} {m q : ℕ} (hp : 3≤p) (hm : 0<m) (hq : 4*q≤m)
    (hqu : sigmaSix p/3≤(q:ℝ)/m) :
    ∃ a≤3*q,
      partScale p m*(F 1 p (sigmaSix p)-3*p/m)≤threeOuterScore p m a := by
  let d := ⌊sigmaSix p*(m:ℝ)/3⌋₊
  let a := 3*d
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hσ,hσ'⟩ := phase_sigma_bounds hp
  have hσ0 : 0<sigmaSix p := by linarith [show half=(1:ℝ)/2 from rfl]
  have hd : (d:ℝ)≤sigmaSix p*(m:ℝ)/3 := Nat.floor_le (by positivity)
  have hd' : sigmaSix p*(m:ℝ)/3<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdq : d≤q := by
    have h := (le_div_iff₀ hmR).mp hqu
    have he : sigmaSix p/3*(m:ℝ)=sigmaSix p*(m:ℝ)/3 := by ring
    rw [he] at h
    exact_mod_cast (hd.trans h)
  have ha : a≤3*q := by dsimp [a]; omega
  have hdm : d≤m := by omega
  have ham : a≤m := by omega
  have hdR : (d:ℝ)/m≤sigmaSix p/3 := (div_le_iff₀ hmR).mpr (by nlinarith only [hd])
  have hdDist : sigmaSix p/3-(d:ℝ)/m≤1/m := by
    apply (le_div_iff₀ hmR).mpr
    have he : (sigmaSix p/3-(d:ℝ)/m)*(m:ℝ)=sigmaSix p*(m:ℝ)/3-d := by field_simp [hmR.ne'] <;> ring
    rw [he]
    linarith
  have haR : (a:ℝ)/m≤sigmaSix p := by
    dsimp [a]; push_cast
    calc (3*(d:ℝ))/m=3*((d:ℝ)/m) := by ring
         _ ≤ sigmaSix p := by linarith
  have haDist : sigmaSix p-(a:ℝ)/m≤3/m := by
    dsimp [a]; push_cast
    have he : sigmaSix p-(3*(d:ℝ))/m=3*(sigmaSix p/3-(d:ℝ)/m) := by ring
    rw [he]
    simp only [div_eq_mul_inv] at hdDist ⊢
    linarith only [hdDist]
  have hD := phase_unit_cost_lipschitz (p:=p) (x:=sigmaSix p/3) (y:=(d:ℝ)/m)
    hp (by linarith) (by linarith) (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hdR)] at hD
  have hdMul := mul_le_mul_of_nonneg_left hdDist (show 0≤p by linarith)
  have hA := phase_unit_cost_lipschitz (p:=p) (x:=sigmaSix p) (y:=(a:ℝ)/m)
    hp hσ0.le (by linarith) (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr haR)] at hA
  have haMul := mul_le_mul_of_nonneg_left haDist (show 0≤p by linarith)
  have hσeq := phase_sigma_balance hp
  refine ⟨a,ha,?_⟩
  unfold threeOuterScore
  apply le_min
  · dsimp [a]
    rw [threeBalanced_multiple,normalized_cost hm hdm]
    have h : F 1 p (sigmaSix p)-3*p/m≤3*F 1 p ((d:ℝ)/m) := by
      simp only [div_eq_mul_inv] at hD hdMul hσeq ⊢
      linarith only [hD,hdMul,hσeq]
    have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=p) hm).le
    linarith only [hh]
  · rw [normalized_cost hm ham]
    apply mul_le_mul_of_nonneg_left _ (partScale_pos (p:=p) hm).le
    simp only [div_eq_mul_inv] at hA haMul ⊢
    linarith only [hA,haMul]

lemma phase_outer_uniform_upper {p : ℝ} {m a : ℕ} (hp : 3≤p) (hm : 8≤m)
    (ha : a≤3*(m/4)) :
    threeOuterScore p m a≤partScale p m*(F 1 p (sigmaSix p)+3*p/m) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have haa : a≤m := by omega
  obtain ⟨hσ,hσ'⟩ := phase_sigma_bounds hp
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
      · have hh' := phase_unit_cost_lipschitz hp (x:=(x:ℝ)/m) (y:=sigmaSix p/3)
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
    rw [←phase_sigma_balance hp] at hsum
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


lemma phase_center_errors {p : ℝ} {m : ℕ} (hp : 3≤p) (hm : 2≤m) :
    partScale p m*(2*F 1 p quarter-2*p/m)≤threeCenterCap p m ∧
    threeCenterCap p m≤partScale p m*(2*F 1 p quarter+2*p/m) := by
  let q:=m/4
  let z:=(m/2+1)/2
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hcost (x : ℕ) (hx : x≤m) (hd : |(x:ℝ)/m-quarter|≤1/m) :
      F 1 p quarter-p/m≤F 1 p ((x:ℝ)/m) ∧
      F 1 p ((x:ℝ)/m)≤F 1 p quarter+p/m := by
    have hx0 : 0≤(x:ℝ)/m := by positivity
    have hx1 : (x:ℝ)/m≤1 := (div_le_iff₀ hmR).mpr
      (by simpa using (show (x:ℝ)≤m by exact_mod_cast hx))
    have hU := phase_unit_cost_lipschitz hp hx0 hx1 quarter_pos.le (by norm_num [quarter])
    have hL := phase_unit_cost_lipschitz hp quarter_pos.le (by norm_num [quarter]) hx0 hx1
    rw [abs_sub_comm quarter ((x:ℝ)/m)] at hL
    have he := mul_le_mul_of_nonneg_left hd (show 0≤p by linarith)
    simp only [div_eq_mul_inv] at hU hL he ⊢
    exact ⟨by linarith only [hL,he],by linarith only [hU,he]⟩
  have hq := hcost q (by omega) (quarter_grid_dist hm0
    (by
      have h : (m:ℝ)≤4*(q:ℝ)+4 := by exact_mod_cast (show m≤4*q+4 by omega)
      linarith)
    (by exact_mod_cast (show 4*q≤m+4 by omega)))
  have hz := hcost z (by omega) (quarter_grid_dist hm0
    (by
      have h : (m:ℝ)≤4*(z:ℝ)+4 := by exact_mod_cast (show m≤4*z+4 by omega)
      linarith)
    (by exact_mod_cast (show 4*z≤m+4 by omega)))
  have hsc := partScale_pos (p:=p) hm0
  change partScale p m*(2*F 1 p quarter-2*p/m)≤F m p q+F m p z ∧
    F m p q+F m p z≤partScale p m*(2*F 1 p quarter+2*p/m)
  rw [normalized_cost hm0 (show q≤m by omega),normalized_cost hm0 (show z≤m by omega)]
  have hL := mul_le_mul_of_nonneg_left (add_le_add hq.1 hz.1) hsc.le
  have hU := mul_le_mul_of_nonneg_left (add_le_add hq.2 hz.2) hsc.le
  simp only [div_eq_mul_inv] at hL hU ⊢
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

lemma phase_cutoff_gates {p v : ℝ} {m : ℕ} (hp : 3≤p) (hm : 2≤m)
    (huv : sigmaSix p/3<v) (hv : v<quarter)
    (hs : 1≤(v-sigmaSix p/3)*(m:ℝ)) :
    ∃ q : ℕ, 4*q≤m ∧ sigmaSix p/3≤(q:ℝ)/m ∧ (q:ℝ)/m≤v ∧
      m/2≤3*q ∧ F m p (3*q:ℕ)≤threeBalanced p m (3*q) := by
  let q := ⌊v*(m:ℝ)⌋₊
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨hσ,hσ'⟩ := phase_sigma_bounds hp
  have hv0 : 0<v := by linarith [show half=(1:ℝ)/2 from rfl]
  have hq1 : (q:ℝ)≤v*(m:ℝ) := Nat.floor_le (by positivity)
  have hq2 : v*(m:ℝ)<(q:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : 4*q≤m := by
    have h := mul_lt_mul_of_pos_right hv hmR
    unfold quarter at h
    have hr : 4*(q:ℝ)≤m := by linarith
    exact_mod_cast hr
  have hqu : sigmaSix p/3≤(q:ℝ)/m := by
    apply (le_div_iff₀ hmR).mpr
    nlinarith only [hq2,hs]
  have hqv : (q:ℝ)/m≤v := (div_le_iff₀ hmR).mpr hq1
  have hsig : sigmaSix p≤(3*(q:ℝ))/m := by linarith only [hqu,show (3*(q:ℝ))/m=3*((q:ℝ)/m) by ring]
  have hsig' : (3*(q:ℝ))/m≤1 := (div_le_iff₀ hmR).mpr
    (by simpa using (show 3*(q:ℝ)≤m by exact_mod_cast (show 3*q≤m by omega)))
  have hmid : m/2≤3*q := by
    have h := (le_div_iff₀ hmR).mp hsig
    have hσR := hσ
    unfold half at hσR
    have h' := mul_lt_mul_of_pos_right hσR hmR
    have hr : (m:ℝ)≤2*(3*(q:ℝ)) := by linarith
    have hn : m≤2*(3*q) := by exact_mod_cast hr
    omega
  refine ⟨q,hq,hqu,hqv,hmid,?_⟩
  have h := phase_sigma_gate_compare hp hsig hsig'
  rw [show ((3*(q:ℝ))/m)/3=(q:ℝ)/m by ring] at h
  rw [threeBalanced_multiple,normalized_cost hm0 (show 3*q≤m by omega),normalized_cost hm0 (show q≤m by omega)]
  push_cast
  have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=p) hm0).le
  linarith only [hh]

-- Under a finite size inequality derived from strict cutoff support,
-- obtain exact original maximum and both individual errors, no assumed
-- center dominance or outer dominance.
theorem phase_large_components {p v h : ℝ} {m : ℕ} (hp : 3≤p) (hm : 8≤m)
    (huv : sigmaSix p/3<v) (hv : v<quarter) (hvh : quarter<h) (hh : h<half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (hs : 1≤(v-sigmaSix p/3)*(m:ℝ)) :
    ∃ q j, m/2≤j ∧ j≤3*q ∧ 4*q≤m ∧
      threeBalanced p m j≤F m p j ∧
      (j<3*q→F m p (j+1:ℕ)≤threeBalanced p m (j+1)) ∧
      maximumValue p 3 m=some (max (threeCenterCap p m) (phaseOuterMaximum p m q j)) ∧
      F 1 p (sigmaSix p)-3*p/m≤phaseOuterMaximum p m q j/partScale p m ∧
      phaseOuterMaximum p m q j/partScale p m≤F 1 p (sigmaSix p)+3*p/m ∧
      2*F 1 p quarter-2*p/m≤threeCenterCap p m/partScale p m ∧
      threeCenterCap p m/partScale p m≤2*F 1 p quarter+2*p/m := by
  obtain ⟨q,hq,hqu,hqv,hmid,hend⟩ := phase_cutoff_gates hp (by omega) huv hv hs
  obtain ⟨j,hj0,hj,hB,hN⟩ := phase_cross_exists hp (by omega) hq hqv hv.le
    (hv.le.trans hvh.le) hh.le ht hlarge hmid
  have hExact := phase_cross_exact hp (by omega) hq hqv hv.le (hv.le.trans hvh.le) hh.le
    ht hlarge hj0 hj hB hN hend
  have hscale := partScale_pos (p:=p) (show 0<m by omega)
  have hL : F 1 p (sigmaSix p)-3*p/m≤phaseOuterMaximum p m q j/partScale p m := by
    obtain ⟨a,ha,hW⟩ := phase_outer_floor_witness hp (show 0<m by omega) hq hqu
    apply (le_div_iff₀ hscale).mpr
    have hcov := phase_cross_controls hp hq hj0 hj hB hN ha
    linarith only [hW,hcov]
  have hU : phaseOuterMaximum p m q j/partScale p m≤F 1 p (sigmaSix p)+3*p/m := by
    apply (div_le_iff₀ hscale).mpr
    unfold phaseOuterMaximum
    have h1 := phase_outer_uniform_upper hp hm (show j≤3*(m/4) by omega)
    have h2 := phase_outer_uniform_upper hp hm (show phaseCut q j≤3*(m/4) by
      unfold phaseCut; omega)
    have h := max_le h1 h2
    linarith only [h]
  obtain ⟨hcL,hcU⟩ := phase_center_errors hp (show 2≤m by omega)
  exact ⟨q,j,hj0,hj,hq,hB,hN,hExact,hL,hU,
    (le_div_iff₀ hscale).mpr (by linarith only [hcL]),(div_le_iff₀ hscale).mpr (by linarith only [hcU])⟩

#print axioms phase_cutoff_gates
#print axioms phase_large_components
end
end SparsePartition.RealPower
