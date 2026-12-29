import ProfileGeneralKInteriorCore

namespace SparsePartition.RealPower
noncomputable section
open Set

lemma generalRoot_bounds {k p : ℝ} (hk : 1<k) (hp : 3≤p) :
    1<generalRoot k p ∧ generalRoot k p≤k^(1/3:ℝ) ∧ generalRoot k p<k := by
  have hp0 : 0<p := by linarith
  have hinv : 1/p≤(1/3:ℝ) := one_div_le_one_div_of_le (by norm_num) hp
  unfold generalRoot
  refine ⟨Real.one_lt_rpow hk (one_div_pos.mpr hp0),
    Real.rpow_le_rpow_of_exponent_le hk.le hinv,?_⟩
  have h := Real.rpow_lt_rpow_of_exponent_lt hk (show 1/p<(1:ℝ) by
    apply (div_lt_iff₀ hp0).mpr; simpa using (show (1:ℝ)<p by linarith))
  simpa only [Real.rpow_one] using h

lemma third_root_cube {k : ℝ} (hk : 0≤k) : (k^(1/3:ℝ))^3=k := by
  rw [←Real.rpow_natCast]
  exact generalK_positive_root_pow hk (by norm_num : (0:ℝ)<3)

/-- Secant comparison for the actual log-defined exponent. All constants
are exact; no numerical evaluation of log/rpow occurs. -/
lemma endpoint_gamma_secant {k p : ℝ} (hk : 8≤k) (hp : 3≤p) :
    (74/63:ℝ)*(generalRoot k p-1)<2*((k/2)^(1/p:ℝ)-1) := by
  let α := generalRoot k p
  let c := k^(1/3:ℝ)
  let d := (2:ℝ)^(1/3:ℝ)
  let γ := (k/2)^(1/p:ℝ)
  let ρ := Real.log (k/2)/Real.log k
  have hk0 : 0<k := by linarith
  have hk2 : 1<k/2 := by linarith
  have hp0 : 0<p := by linarith
  obtain ⟨ha,hac,_⟩ := generalRoot_bounds (show 1<k by linarith) hp
  have ha0 : 1<α := ha
  have hc3 : c^3=k := third_root_cube hk0.le
  have hd3 : d^3=2 := third_root_cube (by norm_num)
  have hc0 : 0<c := Real.rpow_pos_of_pos hk0 _
  have hd0 : 0<d := Real.rpow_pos_of_pos (by norm_num) _
  have hd1 : 1<d := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hc2 : 2≤c := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(2:ℝ)) hc0.le (by norm_num : (0:ℝ)<3)).mp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,hc3]
    norm_num <;> exact hk
  have hdU : d<63/50 := by
    apply (Real.rpow_lt_rpow_iff hd0.le (by norm_num : 0≤(63/50:ℝ)) (by norm_num : (0:ℝ)<3)).mp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,hd3]
    norm_num
  have hlog : 0<Real.log k := Real.log_pos (by linarith)
  have hr0 : 0<ρ := div_pos (Real.log_pos hk2) hlog
  have hr1 : ρ<1 := by
    unfold ρ
    apply (div_lt_iff₀ hlog).mpr
    simpa only [one_mul] using Real.log_lt_log (by linarith : 0<k/2) (by linarith : k/2<k)
  have hγα : α^ρ=γ := by
    apply (Real.mul_log_eq_log_iff (show 0<α by linarith) (show 0<γ by dsimp [γ]; positivity)).mp
    dsimp [α,generalRoot,γ,ρ]
    rw [Real.log_rpow hk0,Real.log_rpow (show 0<k/2 by linarith)]
    field_simp [hlog.ne',hp0.ne'] <;> ring
  have hcd : c^ρ=c/d := by
    apply (Real.mul_log_eq_log_iff hc0 (div_pos hc0 hd0)).mp
    rw [Real.log_div hc0.ne' hd0.ne']
    dsimp [c,d,ρ]
    rw [Real.log_rpow hk0,Real.log_rpow (by norm_num : 0<(2:ℝ)),
      Real.log_div hk0.ne' (by norm_num : (2:ℝ)≠0)]
    field_simp [hlog.ne'] <;> ring
  let a := (c-α)/(c-1)
  let b := (α-1)/(c-1)
  have hden : 0<c-1 := by linarith
  have ha' : 0≤a := div_nonneg (sub_nonneg.mpr hac) hden.le
  have hb' : 0<b := div_pos (sub_pos.mpr ha0) hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hden.ne'] <;> ring
  have he : a*1+b*c=α := by dsimp [a,b]; field_simp [hden.ne'] <;> ring
  have hbc : b*(c-1)=α-1 := by dsimp [b]; field_simp [hden.ne']
  have hsec := (Real.concaveOn_rpow hr0.le hr1.le).2
    (show (1:ℝ)∈Ici 0 by norm_num) (show c∈Ici (0:ℝ) by exact hc0.le) ha' hb'.le hab
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at hsec
  -- a*1+b*c reduced to a+b*c by simp.
  have he' : a+b*c=α := by simpa using he
  rw [he',hγα,hcd] at hsec
  have hsec' : b*(c/d-1)≤γ-1 := by nlinarith only [hsec,hab]
  have hDinv : 1/d≤1 := (div_le_iff₀ hd0).mpr (by simpa using hd1.le)
  have hratio : (2/d-1)*(c-1)≤c/d-1 := by
    have h := mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hDinv)
    have hId : c/d-1-(2/d-1)*(c-1)=(c-2)*(1-1/d) := by ring
    rw [←hId] at h
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio hb'.le
  have hlow : (α-1)*(2/d-1)≤γ-1 := by
    calc
      _ = b*((2/d-1)*(c-1)) := by rw [←hbc]; ring
      _ ≤ _ := hmul
      _ ≤ _ := hsec'
  have hrecip : (100/63:ℝ)<2/d := by
    apply (lt_div_iff₀ hd0).mpr
    linarith only [hdU]
  have hcoef : (74/63:ℝ)<2*(2/d-1) := by linarith
  have hstrict := mul_lt_mul_of_pos_right hcoef (sub_pos.mpr ha0)
  change (74/63:ℝ)*(α-1)<2*(γ-1)
  calc
    _ < 2*(2/d-1)*(α-1) := hstrict
    _ = 2*((α-1)*(2/d-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by norm_num)

lemma endpoint_gap_large {k p : ℝ} (hk : 8≤k) (hp : 3≤p) :
    interiorQ k (generalRoot k p)< interiorEndpointWeight k p := by
  let α := generalRoot k p
  let c := k^(1/3:ℝ)
  have hk0 : 0<k := by linarith
  obtain ⟨ha,hac,_⟩ := generalRoot_bounds (show 1<k by linarith) hp
  have hc3 : c^3=k := third_root_cube hk0.le
  have hc2 : 2≤c := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(2:ℝ)) (show 0≤c by dsimp [c]; positivity)
      (by norm_num : (0:ℝ)<3)).mp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,hc3]
    norm_num <;> exact hk
  have hQ := interiorQ_large_bound hk ha hac hc2 hc3
  have hγ := endpoint_gamma_secant hk hp
  have hK : 1≤k/(k-1) := (le_div_iff₀ (show 0<k-1 by linarith)).mpr (by linarith)
  have hβ : 1≤(k/(k-1))^(1/p:ℝ) := by
    simpa using Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hK (show 0≤1/p by positivity)
  have hb := mul_le_mul_of_nonneg_left hβ (show 0≤k-1 by linarith)
  have hδ : 0<generalRoot k p-1 := by linarith only [ha]
  have hstrict : (221/189:ℝ)*(generalRoot k p-1)<(74/63:ℝ)*(generalRoot k p-1) :=
    mul_lt_mul_of_pos_right (by norm_num) hδ
  unfold interiorEndpointWeight interiorWeight
  linarith only [hQ,hγ,hb,hstrict]

/-- Both lower power comparisons from the frozen exact integer parameters. -/
lemma endpoint_root_lower {k l p α t : ℝ} {d e : ℕ}
    (hk : 0<k) (hl : 0<l) (hp : 0<p) (ht : 0≤t) (hd : 0<d) (he : e≤d)
    (hα : α=generalRoot k p) (htd : t^d=α) (hparam : l^d≤k^(d-e)) :
    t^e≤(k/l)^(1/p:ℝ) := by
  have hK : k^e≤(k/l)^d := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    calc
      _ ≤ k^e*k^(d-e) := mul_le_mul_of_nonneg_left hparam (pow_nonneg hk.le _)
      _ = _ := by rw [←pow_add,show e+(d-e)=d by omega]
  have hpos : 0<(d:ℝ) := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (pow_nonneg ht _) (by positivity : 0≤(k/l)^(1/p:ℝ)) hpos).mp
  rw [Real.rpow_natCast,Real.rpow_natCast,Real.rpow_pow_comm (div_nonneg hk.le hl.le)]
  have hT : (t^e)^d=(k^e)^(1/p:ℝ) := by
    rw [←pow_mul,Nat.mul_comm e d,pow_mul,htd,hα,generalRoot,Real.rpow_pow_comm hk.le]
  rw [hT]
  exact Real.rpow_le_rpow (pow_nonneg hk.le _) hK (by positivity)

lemma endpoint_gap_small_transfer {k d b j : ℕ} {u p : ℝ}
    (hk : 4≤k) (hd : 0<d) (hb : b≤d) (hj : j≤d) (hu : 0<u) (hp : 3≤p)
    (hB : (k-1)^d≤k^(d-b)) (hG : 2^d≤k^(d-j))
    (hTop : (k:ℝ)<(1+u)^(3*d))
    (hPoly : ∀ t:ℝ,1<t→t≤1+u→0<smallInteriorGapPoly k d b j t) :
    interiorQ k (generalRoot k p)< interiorEndpointWeight k p := by
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith
  have hp0 : 0<p := by linarith
  let α := generalRoot (k:ℝ) p
  let c := (k:ℝ)^(1/3:ℝ)
  let t := α^(1/(d:ℝ):ℝ)
  obtain ⟨ha,hac,haK⟩ := generalRoot_bounds (show 1<(k:ℝ) by linarith) hp
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have htd : t^d=α := by
    unfold t
    rw [←Real.rpow_natCast]
    exact generalK_positive_root_pow (by linarith : 0≤α) hdR
  have ht : 1<t := Real.one_lt_rpow ha (one_div_pos.mpr hdR)
  have hc3 : c^3=k := third_root_cube hk0.le
  have hc0 : 0≤c := by dsimp [c]; positivity
  have hcu : c≤(1+u)^d := by
    apply (Real.rpow_le_rpow_iff hc0 (pow_nonneg (show 0≤1+u by linarith) _)
      (by norm_num : (0:ℝ)<3)).mp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,hc3,←pow_mul,Nat.mul_comm d 3]
    exact hTop.le
  have htu : t≤1+u := by
    apply (Real.rpow_le_rpow_iff (show 0≤t by linarith) (show 0≤1+u by linarith) hdR).mp
    rw [Real.rpow_natCast,Real.rpow_natCast,htd]
    exact hac.trans hcu
  have hB' : ((k:ℝ)-1)^d≤(k:ℝ)^(d-b) := by
    have hBcast : ((k-1:ℕ):ℝ)^d≤(k:ℝ)^(d-b) := by exact_mod_cast hB
    simpa only [Nat.cast_sub (show 1≤k by omega),Nat.cast_one] using hBcast
  have hG' : (2:ℝ)^d≤(k:ℝ)^(d-j) := by exact_mod_cast hG
  have hβ := endpoint_root_lower hk0 (show 0<(k:ℝ)-1 by linarith) hp0
    (show 0≤t by linarith) hd hb (rfl : α=generalRoot k p) htd hB'
  have hγ := endpoint_root_lower hk0 (by norm_num : 0<(2:ℝ)) hp0
    (show 0≤t by linarith) hd hj (rfl : α=generalRoot k p) htd hG'
  have h := interiorQ_of_small_poly hk htd.symm haK hβ hγ (hPoly t ht htu)
  simpa only [interiorEndpointWeight,interiorWeight] using h

theorem generalK_endpoint_gap {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    interiorQ k (generalRoot k p)< interiorEndpointWeight k p := by
  by_cases h8 : 8≤k
  · exact endpoint_gap_large (by exact_mod_cast h8) hp
  have hcases : k=4∨k=5∨k=6∨k=7 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · exact endpoint_gap_small_transfer (d:=10) (b:=2) (j:=5) (u:=1/20)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) hp
      smallInteriorGapParams4.1 smallInteriorGapParams4.2.1 smallInteriorGapParams4.2.2
      (fun _=>smallInteriorGap4)
  · exact endpoint_gap_small_transfer (d:=16) (b:=2) (j:=9) (u:=7/200)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) hp
      smallInteriorGapParams5.1 smallInteriorGapParams5.2.1 smallInteriorGapParams5.2.2
      (fun _=>smallInteriorGap5)
  · exact endpoint_gap_small_transfer (d:=10) (b:=1) (j:=6) (u:=1/16)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) hp
      smallInteriorGapParams6.1 smallInteriorGapParams6.2.1 smallInteriorGapParams6.2.2
      (fun _=>smallInteriorGap6)
  · exact endpoint_gap_small_transfer (d:=13) (b:=1) (j:=8) (u:=1/19)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) hp
      smallInteriorGapParams7.1 smallInteriorGapParams7.2.1 smallInteriorGapParams7.2.2
      (fun _=>smallInteriorGap7)


/-- Strict gap in the actual normalized scalar objective, after the all-k
endpoint comparison. This supplies Δ to the later finite rounding bridge. -/
theorem generalK_strict_middle_cap {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    0< interiorEndpointWeight k p ∧
    (k:ℝ)*((k:ℝ)/(((k:ℝ)+1)*interiorEndpointWeight k p))^p
      <F 1 p ((k:ℝ)*generalUnit k p) := by
  let K := (k:ℝ)
  let α := generalRoot K p
  let u := generalUnit K p
  let W := interiorEndpointWeight K p
  let lam := K/((K+1)*W)
  have hK : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hK0 : 0<K := by linarith
  have hk1 : 0<K-1 := by linarith
  have hp0 : 0<p := by linarith
  obtain ⟨ha,_,haK⟩ := generalRoot_bounds (show 1<K by linarith) hp
  have hα0 : 0<α := by linarith
  have hD : 0<K^2-α := by
    nlinarith only [haK,mul_nonneg hK0.le hk1.le]
  have hA : 0<K-α := sub_pos.mpr haK
  have hu0 : 0<u := div_pos hA hD
  have hu1 : u<1 := by
    dsimp [u,generalUnit]
    apply (div_lt_iff₀ hD).mpr
    nlinarith only [mul_pos hK0 hk1]
  have hg0 : 0<g 1 u := by unfold g; exact mul_pos hu0 (sub_pos.mpr hu1)
  have hgEq : g 1 (K*u)=α*g 1 u := by
    unfold g u generalUnit
    change K*((K-α)/(K^2-α))*(1-K*((K-α)/(K^2-α)))=
      α*(((K-α)/(K^2-α))*(1-((K-α)/(K^2-α))))
    field_simp [hD.ne'] <;> ring
  have hQEq : interiorQ K α*g 1 u=K/(K+1) := by
    unfold interiorQ g u generalUnit
    change (K^2-α)^2/((K^2-1)*(K-α))*
      (((K-α)/(K^2-α))*(1-((K-α)/(K^2-α))))=K/(K+1)
    have hQden : 0<K^2-1 := by nlinarith only [hK,mul_nonneg hK0.le hk1.le]
    field_simp [hD.ne',hQden.ne',hA.ne',show K+1≠0 by linarith] <;> ring
  have hW : 0<W := by
    dsimp [W,interiorEndpointWeight,interiorWeight]
    exact add_pos (mul_pos hk1 (Real.rpow_pos_of_pos (div_pos hK0 hk1) _))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hK0 (by norm_num)) _))
  have hGap : interiorQ K α<W := generalK_endpoint_gap hk hp
  have hmul := mul_lt_mul_of_pos_right hGap hg0
  rw [hQEq] at hmul
  have hlam0 : 0<lam := div_pos hK0 (mul_pos (by linarith) hW)
  have hlam : lam<g 1 u := by
    dsimp [lam]
    apply (div_lt_iff₀ (mul_pos (show 0<K+1 by linarith) hW)).mpr
    have h := (div_lt_iff₀ (show 0<K+1 by linarith)).mp hmul
    nlinarith only [h]
  have hroot : α^p=K := generalK_positive_root_pow hK0.le hp0
  have hbalance : F 1 p (K*u)=K*F 1 p u := by
    unfold F
    rw [hgEq,Real.mul_rpow hα0.le hg0.le,hroot]
  refine ⟨hW,?_⟩
  change K*lam^p<F 1 p (K*u)
  rw [hbalance]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hlam0.le hlam hp0) hK0

#print axioms generalK_strict_middle_cap
#print axioms endpoint_gamma_secant
#print axioms endpoint_gap_large
#print axioms endpoint_root_lower
#print axioms endpoint_gap_small_transfer
#print axioms generalK_endpoint_gap
end
end SparsePartition.RealPower
