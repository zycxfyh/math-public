import ProfileGeneralKArgmaxBridge

namespace SparsePartition.RealPower
noncomputable section

/-- Exact continuous crossing on the two genuine score shapes. -/
lemma general_argmax_scalar_cross {p K w : ℝ} (hp:3≤p) (hk:4≤K)
    (hw:0<w) (hkw:K*w≤1) :
    K*F 1 p w≤F 1 p (K*w) ↔ w≤generalUnit K p := by
  have hk0 : 0<K := by linarith
  have hw1 : w≤1 := by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤K by linarith) hw.le,hkw]
  obtain ⟨hα,_,hαK⟩ := generalRoot_bounds (show 1<K by linarith) hp
  have hα0 : 0≤generalRoot K p := by linarith
  have hden : 0<K^2-generalRoot K p := by
    nlinarith only [hαK,mul_nonneg hk0.le (show 0≤K-1 by linarith)]
  have hpow : (generalRoot K p)^p=K := generalK_positive_root_pow (x:=K) hk0.le (show 0<p by linarith)
  have hg : 0≤g 1 w := g_nonneg_norm hw.le hw1
  have hG : 0≤g 1 (K*w) := g_nonneg_norm (mul_nonneg hk0.le hw.le) hkw
  have he : K*F 1 p w=(generalRoot K p*g 1 w)^p := by
    unfold F
    rw [Real.mul_rpow hα0 hg,hpow]
  rw [he]
  unfold F
  rw [Real.rpow_le_rpow_iff (mul_nonneg hα0 hg) hG (by linarith : 0<p)]
  have hL : generalRoot K p*g 1 w=w*(generalRoot K p*(1-w)) := by unfold g; ring
  have hR : g 1 (K*w)=w*(K*(1-K*w)) := by unfold g; ring
  rw [hL,hR,mul_le_mul_iff_of_pos_left hw]
  unfold generalUnit
  rw [le_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith only [h]

/-- Lower bound for the rounded balanced score by its continuous
mean, using the existing verified tangent on [0,1/4]. -/
lemma general_argmax_balanced_lower {p : ℝ} {k m a q : ℕ}
    (hp:3≤p) (hk:0<k) (hm:0<m) (ha:a≤k*q) (hq:2*q≤m)
    (hqv:(q:ℝ)/m≤quarter) :
    (k:ℝ)*F 1 p (((a:ℝ)/m)/(k:ℝ))≤generalBalancedScore p m k a/partScale p m := by
  let K : ℝ := k
  let d := a/k
  let e := a%k
  let w := ((a:ℝ)/m)/K
  have he : e<k := Nat.mod_lt _ hk
  have hs : e+k*d=a := Nat.mod_add_div a k
  have hsR : (e:ℝ)+K*(d:ℝ)=a := by dsimp [K]; exact_mod_cast hs
  have hkR : 0<K := by dsimp [K]; exact_mod_cast hk
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hP := partScale_pos (p:=p) hm
  have hd : d≤q := by
    by_contra! h
    have H := Nat.mul_lt_mul_of_pos_left h hk
    omega
  have hdNext (hpos:0<e) : d+1≤q := by
    by_contra! h
    have heq:d=q := by omega
    rw [heq] at hs
    omega
  have hqM : q≤m := by omega
  have hw0 : 0≤w := by dsimp [w,K]; positivity
  have hwq : w≤(q:ℝ)/m := by
    dsimp [w]
    apply (div_le_iff₀ hkR).mpr
    have haR : (a:ℝ)≤K*(q:ℝ) := by dsimp [K]; exact_mod_cast ha
    apply (div_le_iff₀ hmR).mpr
    convert haR using 1 <;> field_simp [hmR.ne'] <;> ring
  have hwv := hwq.trans hqv
  let x := (d:ℝ)/m
  let y := ((d+1:ℕ):ℝ)/m
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hxQ : x≤quarter := ((div_le_div_of_nonneg_right (by exact_mod_cast hd) hmR.le).trans hqv)
  have hxq : d≤m := hd.trans hqM
  by_cases he0 : e=0
  · have haR : K*(d:ℝ)=a := by simp [he0] at hsR; exact hsR
    have hmean : w=x := by dsimp [w,x,K]; field_simp [hmR.ne',show (k:ℝ)≠0 by exact_mod_cast hk.ne'] <;> nlinarith only [haR]
    change K*F 1 p w≤(((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ))/partScale p m
    rw [he0,normalized_cost hm hxq,hmean]
    simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero]
    dsimp [K,x]
    apply (le_div_iff₀ hP).mpr
    ring_nf <;> exact le_rfl
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hdy : d+1≤q := hdNext (by omega)
  have hyQ : y≤quarter := ((div_le_div_of_nonneg_right (by exact_mod_cast hdy) hmR.le).trans hqv)
  have hL := phase_tangent_quarter hp hw0 hwv hx0 hxQ
  have hR := phase_tangent_quarter hp hw0 hwv hy0 hyQ
  have hKw : K*w=(a:ℝ)/m := by dsimp [w]; field_simp [hkR.ne']
  have hxyMass : (K-(e:ℝ))*x+(e:ℝ)*y=(a:ℝ)/m := by
    dsimp [x,y]
    push_cast
    rw [←hsR]
    ring
  have hmean : (K-(e:ℝ))*(x-w)+(e:ℝ)*(y-w)=0 := by
    nlinarith only [hKw,hxyMass]
  have hmassD := congrArg (fun z:ℝ=>z*D 1 p w) hmean
  have hle := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (show (e:ℝ)≤K by dsimp [K]; exact_mod_cast he.le))
  have hre := mul_le_mul_of_nonneg_left hR (show 0≤(e:ℝ) by positivity)
  unfold tangent at hle hre
  have hnorm : K*F 1 p w≤(K-(e:ℝ))*F 1 p x+(e:ℝ)*F 1 p y := by
    nlinarith only [hle,hre,hmassD]
  change K*F 1 p w≤(((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ))/partScale p m
  rw [Nat.cast_sub he.le,normalized_cost hm hxq,normalized_cost hm (hdy.trans hqM)]
  apply (le_div_iff₀ hP).mpr
  have h := mul_le_mul_of_nonneg_right hnorm hP.le
  dsimp [K,x,y] at h ⊢
  nlinarith only [h]

/-- Continuous upper bound for a true balanced-versus-single crossing. -/
lemma general_argmax_jupper {p : ℝ} {k m q j : ℕ} (hp:3≤p) (hk:4≤k)
    (hm:2≤m) (hj0:m/2≤j) (hj:j≤k*q) (hT:k*q<m)
    (hq:2*q≤m) (hqv:(q:ℝ)/m≤quarter)
    (hB:generalBalancedScore p m k j≤F m p j) :
    (j:ℝ)≤(k:ℝ)*generalUnit k p*(m:ℝ) := by
  let K : ℝ := k
  let w := ((j:ℝ)/m)/K
  have hkR : 0<K := by dsimp [K]; exact_mod_cast (show 0<k by omega)
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hw0 : 0<w := by dsimp [w]; exact div_pos (div_pos (by exact_mod_cast (show 0<j by omega)) hmR) hkR
  have hkw : K*w=(j:ℝ)/m := by dsimp [w]; field_simp [hmR.ne',hkR.ne'] <;> ring
  have hkw1 : K*w≤1 := by
    rw [hkw]
    exact (div_le_iff₀ hmR).mpr (by rw [one_mul]; exact_mod_cast (show j≤m by omega))
  have hBnorm := general_argmax_balanced_lower hp (by omega : 0<k) (by omega : 0<m) hj hq hqv
  have hF : F m p j/partScale p m=F 1 p ((j:ℝ)/m) := by
    rw [normalized_cost (by omega : 0<m) (show j≤m by omega)]
    field_simp [(partScale_pos (p:=p) (show 0<m by omega)).ne']
  have hcmp : K*F 1 p w≤F 1 p (K*w) := by
    rw [hkw,←hF]
    exact hBnorm.trans (div_le_div_of_nonneg_right hB (partScale_pos (p:=p) (show 0<m by omega)).le)
  have hlim := (general_argmax_scalar_cross hp (show 4≤K by dsimp [K]; exact_mod_cast hk) hw0 hkw1).mp hcmp
  have hK := mul_le_mul_of_nonneg_left hlim hkR.le
  rw [hkw] at hK
  exact (div_le_iff₀ hmR).mp hK

/-- The actual floor-multiple is in the last-crossing domain under one
explicit size gate; it is on the correct side of the crossing. -/
lemma general_argmax_floor_data {p : ℝ} {k m q : ℕ} (hp:3≤p) (hk:4≤k)
    (hm:2≤m) (hT:k*q<m) (hqu:generalUnit k p≤(q:ℝ)/m)
    (hsize:(k:ℝ)≤((k:ℝ)*generalUnit k p-half)*(m:ℝ)) :
    ∃ d:ℕ, (d:ℝ)≤generalUnit k p*(m:ℝ) ∧ generalUnit k p*(m:ℝ)<(d:ℝ)+1 ∧
      m/2≤k*d ∧ k*d≤k*q ∧ generalBalancedScore p m k (k*d)≤F m p (k*d:ℕ) := by
  let K : ℝ := k
  let u := generalUnit K p
  let d := ⌊u*(m:ℝ)⌋₊
  have hkR : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0<K := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  obtain ⟨hu0,_,hsig,hcap,_⟩ := generalK_crossing_geometry hkR hp
  have hd : (d:ℝ)≤u*(m:ℝ) := Nat.floor_le (by positivity)
  have hd' : u*(m:ℝ)<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdq : d≤q := by
    exact_mod_cast (hd.trans ((le_div_iff₀ hmR).mp hqu))
  have hkd : k*d≤k*q := Nat.mul_le_mul_left _ hdq
  have hmul := mul_lt_mul_of_pos_left hd' hk0
  have hmidR : (m:ℝ)<2*K*(d:ℝ) := by
    change K≤(K*u-(1/2:ℝ))*(m:ℝ) at hsize
    nlinarith only [hmul,hsize]
  have hmidN : m<2*k*d := by dsimp [K] at hmidR; exact_mod_cast hmidR
  rw [Nat.mul_assoc] at hmidN
  have hmid : m/2≤k*d := by omega
  have hdpos : 0<d := by
    by_contra! hn
    have hd0 : d=0 := by omega
    simp [hd0] at hmidN
  let w := (d:ℝ)/m
  have hw0 : 0<w := div_pos (by exact_mod_cast hdpos) hmR
  have hkw : K*w=((k*d:ℕ):ℝ)/m := by dsimp [w,K]; push_cast; ring
  have hkw1 : K*w≤1 := by rw [hkw]; exact (div_le_iff₀ hmR).mpr (by rw [one_mul]; exact_mod_cast (show k*d≤m by omega))
  have hcmp := (general_argmax_scalar_cross hp hkR hw0 hkw1).2 ((div_le_iff₀ hmR).mpr hd)
  have hqM : q≤m := by
    have H := Nat.mul_le_mul_right q (show 1≤k by omega)
    simp only [one_mul] at H
    omega
  refine ⟨d,hd,hd',hmid,hkd,?_⟩
  rw [general_balanced_multiple (show 0<k by omega),
    normalized_cost (by omega : 0<m) (hdq.trans hqM),
    normalized_cost (by omega : 0<m) (show k*d≤m by omega)]
  rw [hkw] at hcmp
  have H := mul_le_mul_of_nonneg_left hcmp (partScale_pos (p:=p) (show 0<m by omega)).le
  dsimp [K,w] at H
  nlinarith only [H]

#print axioms general_argmax_scalar_cross
#print axioms general_argmax_balanced_lower
#print axioms general_argmax_jupper
#print axioms general_argmax_floor_data
end
end SparsePartition.RealPower
