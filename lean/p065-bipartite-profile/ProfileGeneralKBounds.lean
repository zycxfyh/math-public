import ProfileGeneralKCross
namespace SparsePartition.RealPower
noncomputable section

lemma general_cross_balance {p : ℝ} {k : ℕ} (hk : 4≤k) (hp : 3≤p) :
    F 1 p ((k:ℝ)*generalUnit k p)=(k:ℝ)*F 1 p (generalUnit k p) := by
  obtain ⟨_,_,_,_,h⟩ := generalK_crossing_geometry (show (4:ℝ)≤k by exact_mod_cast hk) hp
  rwa [symmetry] at h

/-- Actual integer cutoff q=floor(vm), with the endpoint on the
decreasing single-coordinate branch. -/
lemma general_cutoff_gates {p v : ℝ} {k m : ℕ} (hp : 3≤p) (hk : 4≤k) (hm : 0<m)
    (huv : generalUnit k p<v) (hv : v<1/((k:ℝ)+1))
    (hs : 1≤(v-generalUnit k p)*(m:ℝ)) :
    ∃ q : ℕ, k*q<m ∧ 2*q≤m ∧ generalUnit k p≤(q:ℝ)/m ∧ (q:ℝ)/m≤v ∧
      m/2≤k*q ∧ F m p (k*q:ℕ)≤generalBalancedScore p m k (k*q) := by
  let K := (k:ℝ)
  let u := generalUnit K p
  let α := generalRoot K p
  let q := ⌊v*(m:ℝ)⌋₊
  have hkR : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0<K := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hu0,huCap,hsig,h0cap,_⟩ := generalK_crossing_geometry hkR hp
  obtain ⟨ha,_,haK⟩ := generalRoot_bounds (show 1<K by linarith) hp
  have hv0 : 0<v := hu0.trans huv
  have hq1 : (q:ℝ)≤v*(m:ℝ) := Nat.floor_le (by positivity)
  have hq2 : v*(m:ℝ)<(q:ℝ)+1 := Nat.lt_floor_add_one _
  have hqu : u≤(q:ℝ)/m := by
    apply (le_div_iff₀ hmR).mpr
    nlinarith only [hq2,hs]
  have hqv : (q:ℝ)/m≤v := (div_le_iff₀ hmR).mpr hq1
  have hvK : K*v<1 := by
    have H := (lt_div_iff₀ (show 0<K+1 by linarith)).mp hv
    nlinarith only [H,hv0]
  have hT : k*q<m := by
    have h1 := mul_le_mul_of_nonneg_left hq1 hk0.le
    have h2 := mul_lt_mul_of_pos_right hvK hmR
    have hr : K*(q:ℝ)<m := by nlinarith only [h1,h2]
    dsimp [K] at hr
    exact_mod_cast hr
  have hq : 2*q≤m := by
    have H : v<quarter := hv.trans ((div_lt_iff₀ (show 0<K+1 by linarith)).mpr
      (by unfold quarter; linarith))
    have h2 := mul_lt_mul_of_pos_right H hmR
    unfold quarter at h2
    have hr : 2*(q:ℝ)≤m := by linarith
    exact_mod_cast hr
  have hmid : m/2≤k*q := by
    have h1 := (le_div_iff₀ hmR).mp hqu
    have h2 := mul_le_mul_of_nonneg_left h1 hk0.le
    have h3 := mul_lt_mul_of_pos_right hsig hmR
    unfold half at h3
    have H : (m:ℝ)≤2*K*(q:ℝ) := by nlinarith only [h2,h3]
    dsimp [K] at H
    have H' : m≤2*k*q := by exact_mod_cast H
    rw [Nat.mul_assoc] at H'
    omega
  let w := (q:ℝ)/m
  have hw0 : 0≤w := by dsimp [w]; positivity
  have hkw1 : K*w≤1 := by
    dsimp [w,K]
    rw [show (k:ℝ)*((q:ℝ)/m)=((k:ℝ)*q)/m by ring]
    apply (div_le_iff₀ hmR).mpr
    rw [one_mul]
    exact_mod_cast (show k*q≤m by omega)
  have hw1 : w≤1 := by
    have H := mul_le_mul_of_nonneg_right (show 1≤K by linarith) hw0
    linarith only [H,hkw1]
  have hD : 0<K^2-α := by nlinarith only [haK,mul_nonneg hk0.le (show 0≤K-1 by linarith)]
  have hcross : (K-α)≤(K^2-α)*w := by
    change (K-α)/(K^2-α)≤w at hqu
    have H := (div_le_iff₀ hD).mp hqu
    nlinarith only [H]
  have hmul := mul_nonpos_of_nonneg_of_nonpos hw0 (show K-α-(K^2-α)*w≤0 by linarith)
  have hg : g 1 (K*w)≤α*g 1 w := by unfold g; nlinarith only [hmul]
  have hpow : α^p=K := generalK_positive_root_pow hk0.le (by linarith)
  have hC := Real.rpow_le_rpow (g_nonneg_norm (mul_nonneg hk0.le hw0) hkw1) hg (show 0≤p by linarith)
  rw [Real.mul_rpow (show 0≤α by linarith) (g_nonneg_norm hw0 hw1),hpow] at hC
  change F 1 p (K*w)≤K*F 1 p w at hC
  refine ⟨q,hT,hq,hqu,hqv,hmid,?_⟩
  rw [general_balanced_multiple (show 0<k by omega),normalized_cost hm hT.le,normalized_cost hm (show q≤m by omega)]
  push_cast
  change partScale p m*F 1 p ((K*(q:ℝ))/m)≤K*(partScale p m*F 1 p ((q:ℝ)/m))
  rw [show (K*(q:ℝ))/m=K*w by dsimp [w]; ring]
  calc
    _ ≤ partScale p m*(K*F 1 p w) := mul_le_mul_of_nonneg_left hC (partScale_pos (p:=p) hm).le
    _ = _ := by ring

lemma general_outer_floor_witness {p : ℝ} {k m q : ℕ} (hp : 3≤p) (hk : 4≤k)
    (hm : 0<m) (hT : k*q<m) (hq : 2*q≤m) (hqu : generalUnit k p≤(q:ℝ)/m) :
    ∃ a≤k*q, partScale p m*(F 1 p ((k:ℝ)*generalUnit k p)-(k:ℝ)*p/m)≤generalOuterScore p k m a := by
  let K:ℝ := k
  let u := generalUnit K p
  let d := ⌊u*(m:ℝ)⌋₊
  let a := k*d
  have hkR : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0<K := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hp0 : 0≤p := by linarith
  obtain ⟨hu0,huCap,hsig,h0cap,_⟩ := generalK_crossing_geometry hkR hp
  have hCap0 : 0<1/(K+1) := one_div_pos.mpr (by linarith)
  have hsig1 : K*u≤1 := by linarith only [hCap0,h0cap]
  have hu1 : u≤1 := by have H := mul_le_mul_of_nonneg_right (show 1≤K by linarith) hu0.le
                       linarith only [H,hsig1]
  have hd : (d:ℝ)≤u*(m:ℝ) := Nat.floor_le (by positivity)
  have hd' : u*(m:ℝ)<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdq : d≤q := by
    have H := (le_div_iff₀ hmR).mp hqu
    exact_mod_cast (hd.trans H)
  have ha : a≤k*q := Nat.mul_le_mul_left k hdq
  have hdm : d≤m := by omega
  have ham : a≤m := by omega
  have hdR : (d:ℝ)/m≤u := (div_le_iff₀ hmR).mpr hd
  have hdDist : u-(d:ℝ)/m≤1/m := by
    apply (le_div_iff₀ hmR).mpr
    have he : (u-(d:ℝ)/m)*(m:ℝ)=u*m-d := by field_simp [hmR.ne'] <;> ring
    rw [he]; linarith
  have hAeq : (a:ℝ)/m=K*((d:ℝ)/m) := by dsimp [a,K]; push_cast; ring
  have haR : (a:ℝ)/m≤K*u := by rw [hAeq]; exact mul_le_mul_of_nonneg_left hdR hk0.le
  have haDist : K*u-(a:ℝ)/m≤K/m := by
    rw [hAeq,show K*u-K*((d:ℝ)/m)=K*(u-(d:ℝ)/m) by ring]
    have H := mul_le_mul_of_nonneg_left hdDist hk0.le
    simpa [div_eq_mul_inv] using H
  have hd1 : (d:ℝ)/m≤1 := hdR.trans hu1
  have ha1 : (a:ℝ)/m≤1 := haR.trans hsig1
  have hD := phase_unit_cost_lipschitz hp hu0.le hu1 (by positivity : 0≤(d:ℝ)/m) hd1
  rw [abs_of_nonneg (sub_nonneg.mpr hdR)] at hD
  have hdMul := mul_le_mul_of_nonneg_left hdDist hp0
  have hA := phase_unit_cost_lipschitz hp (mul_nonneg hk0.le hu0.le) hsig1 (by positivity : 0≤(a:ℝ)/m) ha1
  rw [abs_of_nonneg (sub_nonneg.mpr haR)] at hA
  have haMul := mul_le_mul_of_nonneg_left haDist hp0
  have hbal := general_cross_balance hk hp
  have hD' : F 1 p u-p/m≤F 1 p ((d:ℝ)/m) := by
    simp only [div_eq_mul_inv] at hD hdMul ⊢
    linarith only [hD,hdMul]
  have hDk := mul_le_mul_of_nonneg_left hD' hk0.le
  have hL : F 1 p (K*u)-K*p/m≤K*F 1 p ((d:ℝ)/m) := by
    change F 1 p (K*u)-K*p/m≤_
    have H : F 1 p (K*u)=K*F 1 p u := hbal
    rw [H]
    simp only [div_eq_mul_inv] at hDk ⊢
    nlinarith only [hDk]
  have hR : F 1 p (K*u)-K*p/m≤F 1 p ((a:ℝ)/m) := by
    simp only [div_eq_mul_inv] at hA haMul ⊢
    nlinarith only [hA,haMul]
  refine ⟨a,ha,?_⟩
  unfold generalOuterScore
  apply le_min
  · dsimp [a]
    rw [general_balanced_multiple (show 0<k by omega),normalized_cost hm hdm]
    have H := mul_le_mul_of_nonneg_left hL (partScale_pos (p:=p) hm).le
    dsimp [K] at H
    nlinarith only [H]
  · rw [normalized_cost hm ham]
    exact mul_le_mul_of_nonneg_left hR (partScale_pos (p:=p) hm).le

lemma general_outer_uniform_upper {p : ℝ} {k m a : ℕ} (hp : 3≤p) (hk : 4≤k)
    (hm : 0<m) (ha : a<m) :
    generalOuterScore p k m a≤partScale p m*(F 1 p ((k:ℝ)*generalUnit k p)+(k:ℝ)*p/m) := by
  let K : ℝ := k
  let u := generalUnit K p
  have hkR : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0<K := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hu0,huCap,hsig,h0cap,_⟩ := generalK_crossing_geometry hkR hp
  have hCap0 : 0<1/(K+1) := one_div_pos.mpr (by linarith)
  have hsig1 : K*u≤1 := by linarith only [hCap0,h0cap]
  have hbal := general_cross_balance hk hp
  have hErr : 0≤K*p/m := by positivity
  by_cases h : (a:ℝ)/m≤K*u
  · apply (min_le_left _ _).trans
    have hU := rounded_residual_upper hp (show 0<k by omega) ha
    apply hU.trans
    have hx : (a:ℝ)/K/m≤u := by
      rw [show (a:ℝ)/K/m=((a:ℝ)/m)/K by ring]
      exact (div_le_iff₀ hk0).mpr (by nlinarith only [h])
    have huHalf : 2*u≤1 := by
      have H : 1/(K+1)≤(1:ℝ)/4 := (div_le_iff₀ (show 0<K+1 by linarith)).mpr (by linarith)
      linarith only [huCap,H]
    have hF : F 1 p ((a:ℝ)/K/m)≤F 1 p u := by
      rcases eq_or_lt_of_le hx with he|he
      · rw [he]
      exact (low_strict (m:=1) (by linarith) (by positivity) he huHalf).le
    have hM := mul_le_mul_of_nonneg_left hF hk0.le
    have hbal' : F 1 p (K*u)=K*F 1 p u := hbal
    apply mul_le_mul_of_nonneg_left _ (partScale_pos (p:=p) hm).le
    change K*F 1 p ((a:ℝ)/K/m)+K*p/m≤F 1 p (K*u)+K*p/m
    rw [hbal']; linarith only [hM]
  · apply (min_le_right _ _).trans
    rw [normalized_cost hm ha.le]
    have h1 : (a:ℝ)/m≤1 := (div_le_iff₀ hmR).mpr (by rw [one_mul]; exact_mod_cast ha.le)
    have h2 : 0≤(a:ℝ)/m := by positivity
    have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0≤(a:ℝ)/m-K*u by linarith)
      (show 1-(a:ℝ)/m-K*u≤0 by unfold half at hsig; linarith)
    have hG : g 1 ((a:ℝ)/m)≤g 1 (K*u) := by unfold g; nlinarith only [hprod]
    have hR := Real.rpow_le_rpow (g_nonneg_norm h2 h1) hG (show 0≤p by linarith)
    apply mul_le_mul_of_nonneg_left _ (partScale_pos (p:=p) hm).le
    change F 1 p ((a:ℝ)/m)≤F 1 p (K*u)+K*p/m
    exact hR.trans (le_add_of_nonneg_right hErr)

#print axioms general_cutoff_gates
#print axioms general_outer_floor_witness
#print axioms general_outer_uniform_upper
end
end SparsePartition.RealPower
