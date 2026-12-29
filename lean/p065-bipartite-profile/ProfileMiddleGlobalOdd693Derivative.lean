import ProfileMiddleGlobalSharpNative

namespace SparsePartition.RealPower
noncomputable section
open Set
open scoped BigOperators
open SimpleGraph

/-- Elementary real derivative tightening. Concave-power Bernoulli
and three exact polynomial identities replace a new log derivative. -/
theorem interD_55_16 {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) : interD p x ≤ 55/16 := by
  let t := 1-2*x
  let u := t^2
  let b := interBase x
  let q := p-2
  let E := (2+q)*(1-q*u)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+t by linarith)]
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hb : b=1-u := by dsimp [b,u,t]; unfold interBase g; ring
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hb' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  by_cases hbz : b=0
  · change 4*t*p*b^(p-1) ≤ 55/16
    rw [hbz,Real.zero_rpow (show p-1≠0 by linarith)]
    norm_num
  have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
  have hbern := rpow_one_add_le_one_add_mul_self (s:=-u) (p:=q) (by linarith) hq0 hq1
  have hB : b^q ≤ 1-q*u := by
    rw [show 1+(-u)=b by linarith [hb]] at hbern
    linarith only [hbern]
  have hpw : b^(p-1)=b*b^q := by
    rw [show p-1=1+q by dsimp [q]; ring,Real.rpow_add hbpos,Real.rpow_one]
  have hD : interD p x ≤ 4*t*(1-u)*E := by
    change 4*t*p*b^(p-1) ≤ _
    rw [hpw]
    have H := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*t*p*b by positivity)
    dsimp [E,q]
    rw [hb] at H ⊢
    dsimp [q] at H
    nlinarith only [H]
  by_cases Hlow : u ≤ 1/4
  · have hprod : (3+q)*u ≤ 1 := by
      have H := mul_le_mul_of_nonneg_right (show 3+q ≤ 4 by linarith) hu0
      linarith only [H,Hlow]
    have hE : E ≤ 3*(1-u) := by
      have H := mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ 1-(3+q)*u by linarith)
      dsimp [E]; nlinarith only [H]
    have H := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*t*(1-u) by positivity)
    have HD : interD p x ≤ 12*(t*(1-u)^2) := by nlinarith only [hD,H]
    let v := 5*u-1
    have hv : v ≤ 1/4 := by dsimp [v]; linarith
    have hpoly : 0 ≤ 160-80*v+15*v^2-v^3 := by
      have HH := mul_le_mul_of_nonneg_left hv (sq_nonneg v)
      nlinarith only [HH,hv,sq_nonneg v]
    have fact := mul_nonneg (sq_nonneg v) hpoly
    have hsq : u*(1-u)^4 ≤ 256/3125 := by
      dsimp [v] at fact
      nlinarith only [fact]
    have he : (t*(1-u)^2)^2=u*(1-u)^4 := by dsimp [u]; ring
    have htB : t*(1-u)^2 ≤ 55/192 := by
      by_contra! h
      have HH := mul_pos (sub_pos.mpr h) (show 0 < t*(1-u)^2+55/192 by positivity)
      nlinarith only [HH,he,hsq]
    linarith only [HD,htB]
  by_cases Hhigh : 1/2 ≤ u
  · have hE : E ≤ 2 := by
      have H := mul_le_mul_of_nonneg_right Hhigh (show 0 ≤ 2+q by linarith)
      have hh := mul_nonneg hq0 (show 0 ≤ (2+q)*u-1 by linarith)
      dsimp [E]; nlinarith only [hh]
    have H := mul_le_mul_of_nonneg_left hE (show 0 ≤ 4*t*(1-u) by positivity)
    have HD : interD p x ≤ 8*(t*(1-u)) := by nlinarith only [hD,H]
    have hsq : u*(1-u)^2 ≤ 4/27 := by
      have HH := mul_nonneg (sq_nonneg (u-1/3)) (show 0 ≤ 4/3-u by linarith)
      nlinarith only [HH]
    have he : (t*(1-u))^2=u*(1-u)^2 := by dsimp [u]; ring
    have htb : t*(1-u) ≤ 2/5 := by
      by_contra! h
      have HH := mul_pos (sub_pos.mpr h) (show 0 < t*(1-u)+2/5 by positivity)
      nlinarith only [HH,he,hsq]
    linarith only [HD,htb]
  · have huLo : 1/4 ≤ u := by linarith
    have huHi : u ≤ 1/2 := by linarith
    have htpos : 0 < t := by
      by_contra! h
      have htzero : t=0 := by linarith
      dsimp [u] at huLo
      rw [htzero] at huLo
      norm_num at huLo
    have hE : 4*u*E ≤ (1+2*u)^2 := by
      dsimp [E]
      nlinarith only [sq_nonneg (1-2*u*(1+q))]
    have hm1 := mul_le_mul_of_nonneg_right hD ht0
    have hm2 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 1-u by linarith)
    have HD : interD p x*t ≤ (1-u)*(1+2*u)^2 := by
      dsimp [u] at hm1 hm2 ⊢
      nlinarith only [hm1,hm2]
    let v := 4*u-1
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv1 : v ≤ 1 := by dsimp [v]; linarith
    have v5 : v^5 ≤ v^4 := by
      have H := mul_le_mul_of_nonneg_left hv1 (pow_nonneg hv0 4)
      nlinarith only [H]
    have v2 : v^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv1) (show 0 ≤ 1+v by linarith)]
    have v6 : v^6 ≤ v^4 := by
      have H := mul_le_mul_of_nonneg_left v2 (pow_nonneg hv0 4)
      nlinarith only [H]
    have hpoly : 0 ≤ 243*v+81*v^2+108*v^3+9*v^4-6*v^5-v^6 := by
      nlinarith only [v5,v6,hv0,pow_nonneg hv0 2,pow_nonneg hv0 3,pow_nonneg hv0 4]
    have hsq : ((1-u)*(1+2*u)^2)^2 ≤ (729/64)*u := by
      dsimp [v] at hpoly
      nlinarith only [hpoly]
    by_contra! h
    have hmul := mul_lt_mul_of_pos_right h htpos
    have hB' : (55/16)*t < (1-u)*(1+2*u)^2 := hmul.trans_le HD
    have hsum : 0 < (1-u)*(1+2*u)^2+(55/16)*t := by
      have H := mul_pos (by norm_num : (0:ℝ) < 55/16) htpos
      have HH : 0 ≤ (1-u)*(1+2*u)^2 := by positivity
      linarith
    have hbad := mul_pos (sub_pos.mpr hB') hsum
    dsimp [u] at hsq huLo hbad
    nlinarith only [hbad,hsq,huLo]

lemma interD_lipschitz_55_16 {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    interF p y ≤ interF p x+(55/16)*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (interF p) (interD p) hlt
    (fun t _=>(interF_deriv (by linarith : 1 ≤ p) t).continuousAt.continuousWithinAt)
    (fun t _=>interF_deriv (by linarith : 1 ≤ p) t)
  have hD := interD_55_16 (x:=c) hp hp3 (by linarith [hc.1]) (by linarith [hc.2])
  rw [he] at hD
  have H := (div_le_iff₀ (sub_pos.mpr hlt)).mp hD
  linarith only [H]


#print axioms interD_55_16
#print axioms interD_lipschitz_55_16
end
end SparsePartition.RealPower
