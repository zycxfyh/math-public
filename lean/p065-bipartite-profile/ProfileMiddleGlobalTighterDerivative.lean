import ProfileMiddleGlobalRound

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- For a nonnegative t on the low half, the power derivatives are
uniformly small. These two exact univariate factorizations replace
the previous coarse estimate 12; no numerical optimization. -/
lemma interD_tighter {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) : interD p x ≤ 4 := by
  let t := 1-2*x
  let u := t^2
  let b := interBase x
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+t by linarith)]
  have hb0 : 0 ≤ b := (interBase_bounds hx (by linarith)).1
  have hb1 : b ≤ 1 := (interBase_bounds hx (by linarith)).2
  have hb : b=1-u := by dsimp [b,u,t]; unfold interBase g; ring
  have hD : interD p x=4*t*p*b^(p-1) := rfl
  rw [hD]
  by_cases H : p ≤ 5/2
  · have hpow := Real.rpow_le_rpow_of_exponent_ge' hb0 hb1
      (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ p-1 by linarith)
    rw [Real.rpow_one] at hpow
    have hpw := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4*t*p by positivity)
    have hsq : u*(1-u)^2 ≤ 4/27 := by
      have HH := mul_nonneg (sq_nonneg (u-1/3)) (show 0 ≤ 4/3-u by linarith)
      nlinarith only [HH]
    have he : (t*b)^2=u*(1-u)^2 := by rw [hb]; dsimp [u]; ring
    have htb : t*b ≤ 2/5 := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (show 0 < t*b+2/5 by linarith)
      nlinarith only [hh,he,hsq]
    have hfactor := mul_le_mul_of_nonneg_right H (show 0 ≤ 4*t*b by positivity)
    nlinarith only [hpw,hfactor,htb]
  · have hpow := Real.rpow_le_rpow_of_exponent_ge' hb0 hb1
      (by norm_num : (0:ℝ) ≤ 3/2) (show (3/2:ℝ) ≤ p-1 by linarith)
    have hpw := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4*t*p by positivity)
    have hsq : u*(1-u)^3 ≤ 27/256 := by
      have HH := mul_nonneg (sq_nonneg (u-1/4)) (show 0 ≤ (u-5/4)^2+1/8 by positivity)
      nlinarith only [HH]
    have hpower : (b^(3/2:ℝ))^2=b^3 := by
      rw [← Real.rpow_mul_natCast hb0 (3/2) 2,
        show (3/2:ℝ)*(2:ℕ)=3 by norm_num,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    have he : (t*b^(3/2:ℝ))^2=u*(1-u)^3 := by rw [mul_pow,hpower,hb]
    have hz : 0 ≤ t*b^(3/2:ℝ) := mul_nonneg ht (Real.rpow_nonneg hb0 _)
    have htb : t*b^(3/2:ℝ) ≤ 1/3 := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (show 0 < t*b^(3/2:ℝ)+1/3 by linarith)
      nlinarith only [hh,he,hsq]
    have hfactor := mul_le_mul_of_nonneg_right hp3 (show 0 ≤ 4*(t*b^(3/2:ℝ)) by positivity)
    nlinarith only [hpw,hfactor,htb]

/-- Narrowing the rounded-bin interval genuinely improves the
curvature bound. No assumption on the original optimal quota. -/
lemma interDD_local_tighter {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 3/20 ≤ x) (hx1 : x ≤ 1/2) : interDD p x ≤ 26 := by
  let b := interBase x
  have hb0 : 0 ≤ b := (interBase_bounds (by linarith) (by linarith)).1
  have hb1 : b ≤ 1 := (interBase_bounds (by linarith) (by linarith)).2
  have hbHalf : (1/2:ℝ) ≤ b := by
    dsimp [b]
    unfold interBase g
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-(3/20:ℝ)-x by linarith)]
  have he : (1-2*x)^2=1-b := by dsimp [b]; unfold interBase g; ring
  have hD : interDD p x=p*b^(p-2)*(16*(p-1)*(1-b)-8*b) := by
    unfold interDD
    change p*b^(p-2)*(16*(p-1)*(1-2*x)^2-8*b)=_
    rw [he]
  rw [hD]
  have hpw0 : 0 ≤ b^(p-2) := Real.rpow_nonneg hb0 _
  have hfac0 : 0 ≤ p*b^(p-2) := mul_nonneg (by linarith) hpw0
  by_cases H : p ≤ 5/2
  · have hmain : 16*(p-1)*(1-b)-8*b ≤ 8 := by
      have HH := mul_le_mul_of_nonneg_right
        (show 16*(p-1) ≤ 24 by linarith) (show 0 ≤ 1-b by linarith)
      linarith only [HH,hbHalf]
    have hpow := Real.rpow_le_one hb0 hb1 (show 0 ≤ p-2 by linarith)
    have hfac := mul_le_mul_of_nonneg_left hpow (show 0 ≤ p by linarith)
    have H' := mul_le_mul_of_nonneg_left hmain hfac0
    nlinarith only [H',hfac,H]
  · have hQ : 16*(p-1)*(1-b)-8*b ≤ 32-40*b := by
      have HH := mul_le_mul_of_nonneg_right
        (show 16*(p-1) ≤ 32 by linarith) (show 0 ≤ 1-b by linarith)
      linarith only [HH]
    have H' := mul_le_mul_of_nonneg_left hQ hfac0
    by_cases hb8 : b ≤ 4/5
    · have hQ0 : 0 ≤ 32-40*b := by linarith
      have hpow := Real.rpow_le_rpow_of_exponent_ge' hb0 hb1
        (by norm_num : (0:ℝ) ≤ 1/2) (show (1/2:ℝ) ≤ p-2 by linarith)
      have hsqpow : (b^(1/2:ℝ))^2=b := by
        rw [← Real.rpow_mul_natCast hb0 (1/2) 2,
          show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one]
      have hpoly : b*(32-40*b)^2 ≤ 72 := by
        have hsq := mul_le_mul_of_nonneg_left hb8 hb0
        have hP : 0 ≤ -100*b^2+110*b-9 := by nlinarith only [hsq,hbHalf]
        have HH := mul_nonneg (sub_nonneg.mpr hbHalf) hP
        nlinarith only [HH]
      have hz : 0 ≤ b^(1/2:ℝ)*(32-40*b) :=
        mul_nonneg (Real.rpow_nonneg hb0 _) hQ0
      have hs : b^(1/2:ℝ)*(32-40*b) ≤ 26/3 := by
        have HE : (b^(1/2:ℝ)*(32-40*b))^2=b*(32-40*b)^2 := by rw [mul_pow,hsqpow]
        by_contra! h
        have hh := mul_pos (sub_pos.mpr h)
          (show 0 < b^(1/2:ℝ)*(32-40*b)+26/3 by linarith)
        nlinarith only [hh,HE,hpoly]
      have h1 := mul_le_mul_of_nonneg_right hpow hQ0
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p by linarith)
      have h3 := mul_le_mul_of_nonneg_left hs (show 0 ≤ p by linarith)
      nlinarith only [H',h2,h3,hp3]
    · have hQneg : 32-40*b ≤ 0 := by linarith
      exact H'.trans ((mul_nonpos_of_nonneg_of_nonpos hfac0 hQneg).trans (by norm_num))

lemma interD_lipschitz_tighter {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    interF p y ≤ interF p x+4*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (interF p) (interD p) hlt
    (fun t _=>(interF_deriv (by linarith : 1 ≤ p) t).continuousAt.continuousWithinAt)
    (fun t _=>interF_deriv (by linarith : 1 ≤ p) t)
  have hD := interD_tighter (x:=c) hp hp3 (by linarith [hc.1]) (by linarith [hc.2])
  rw [he] at hD
  have H := (div_le_iff₀ (sub_pos.mpr hlt)).mp hD
  linarith only [H]

/-- Exact local derivative increment, for the actual rounded bin range. -/
lemma interD_increment_tighter {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 3/20 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    interD p y-interD p x ≤ 26*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (interD p) (interDD p) hlt
    (interD_continuous hp).continuousOn
    (fun t ht=>interD_deriv p (by linarith [ht.1]) (by linarith [ht.2]))
  have H := interDD_local_tighter (x:=c) hp hp3 (by linarith [hc.1]) (by linarith [hc.2])
  rw [he] at H
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp H

#print axioms interD_tighter
#print axioms interDD_local_tighter
#print axioms interD_lipschitz_tighter
#print axioms interD_increment_tighter
end
end SparsePartition.RealPower
