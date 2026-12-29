import ProfileMiddleGlobalScalar

namespace SparsePartition.RealPower
noncomputable section
open Set

def interD (p x : ℝ) := 4*(1-2*x)*p*(interBase x)^(p-1)
def interDD (p x : ℝ) :=
  p*(interBase x)^(p-2)*(16*(p-1)*(1-2*x)^2-8*interBase x)

lemma interBase_deriv (x : ℝ) : HasDerivAt interBase (4*(1-2*x)) x := by
  exact (g_deriv 1 x).const_mul 4

lemma interF_deriv {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (interF p) (interD p x) x := by
  exact (interBase_deriv x).rpow_const (p:=p) (Or.inr hp)

lemma interD_deriv (p : ℝ) {x : ℝ} (hx : 0<x) (hx1 : x<1/2) :
    HasDerivAt (interD p) (interDD p x) x := by
  have hbase : 0 < interBase x := by unfold interBase g; exact mul_pos (by norm_num) (mul_pos hx (by linarith))
  have hA : HasDerivAt (fun y : ℝ => 4*(1-2*y)*p) (-8*p) x := by
    convert ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul (2:ℝ))).const_mul (4:ℝ)).mul_const p) using 1
    · funext u
      change 4*(1-2*u)*p=4*(1-2*u)*p
      ring
    · ring
  have hB := (interBase_deriv x).rpow_const (p:=p-1) (Or.inl hbase.ne')
  rw [show p-1-1=p-2 by ring] at hB
  have hpw : (interBase x)^(p-1)=(interBase x)^(p-2)*interBase x := by
    rw [show p-1=p-2+1 by ring,Real.rpow_add hbase,Real.rpow_one]
  convert hA.mul hB using 1 <;> try rfl
  simp only [interDD,hpw]
  ring

/-- Uniform second derivative upper bound on the open low half,
not an absolute second derivative bound or a heuristic estimate. -/
lemma interDD_upper {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0<x) (hx1 : x<1/2) : interDD p x ≤ 96 := by
  have hb := interBase_bounds hx.le (by linarith)
  have hz : 0 ≤ 1-2*x := by linarith
  have hsq : (1-2*x)^2 ≤ 1 := by
    nlinarith only [mul_nonneg hz (show 0 ≤ 2*x by positivity)]
  have hprod : 16*(p-1)*(1-2*x)^2 ≤ 32 := by
    have H := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 16*(p-1) by linarith)
    linarith only [H,hp3]
  have hQ : 16*(p-1)*(1-2*x)^2-8*interBase x ≤ 32 := by linarith only [hprod,hb.1]
  have hpow := Real.rpow_le_one hb.1 hb.2 (show 0 ≤ p-2 by linarith)
  have hfac0 : 0 ≤ p*(interBase x)^(p-2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hb.1 _)
  have hfac : p*(interBase x)^(p-2) ≤ 3 := by
    have H := mul_le_mul_of_nonneg_left hpow (show 0 ≤ p by linarith)
    linarith only [H,hp3]
  unfold interDD
  exact (mul_le_mul_of_nonneg_left hQ hfac0).trans
    (by nlinarith only [hfac])

lemma interD_continuous {p : ℝ} (hp : 2 ≤ p) : Continuous (interD p) := by
  have hb : Continuous interBase := by unfold interBase g; fun_prop
  have hpow : Continuous (fun x : ℝ => interBase x ^ (p-1)) :=
    (Real.continuous_rpow_const (show 0 ≤ p-1 by linarith)).comp hb
  have hlinear : Continuous (fun x : ℝ => 4*(1-2*x)*p) := by fun_prop
  exact hlinear.mul hpow

lemma interD_increment {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    interD p y-interD p x ≤ 96*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (interD p) (interDD p) hlt
    (interD_continuous hp).continuousOn
    (fun t ht=>interD_deriv p (by linarith [ht.1]) (by linarith [ht.2]))
  have H := interDD_upper (x:=c) hp hp3 (by linarith [hc.1]) (by linarith [hc.2])
  rw [he] at H
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp H

/-- Taylor upper bound with the exact 48 coefficient; MVT of the
convex difference 48 x^2-f(x) also handles endpoints x=0 and y=1/2. -/
theorem interF_tangent_upper {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/2) (hy : 0 ≤ y) (hy1 : y ≤ 1/2) :
    interF p y ≤ interF p x+interD p x*(y-x)+48*(y-x)^2 := by
  let H : ℝ→ℝ := fun t=>48*t^2-interF p t
  let Hd : ℝ→ℝ := fun t=>96*t-interD p t
  have hder (t : ℝ) : HasDerivAt H (Hd t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (48:ℝ)).sub
      (interF_deriv (by linarith : 1 ≤ p) t) using 1
    · funext u
      change 48*u^2-interF p u=48*u^2-interF p u
      rfl
    · change 96*t-interD p t=48*((2:ℝ)*t^(2-1:ℕ)*1)-interD p t
      norm_num <;> ring
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) : Hd a ≤ Hd b := by
    have hi := interD_increment hp hp3 ha hab hb
    dsimp [Hd]
    linarith
  have slope {a b : ℝ} (hab : a<b) :
      ∃ c∈Ioo a b, Hd c=(H b-H a)/(b-a) :=
    exists_hasDerivAt_eq_slope H Hd hab
      (fun t _=>(hder t).continuousAt.continuousWithinAt) (fun t _=>hder t)
  have ht : H x+Hd x*(y-x) ≤ H y := by
    rcases lt_trichotomy x y with h|rfl|h
    · obtain ⟨c,hc,he⟩ := slope h
      have hh := hmono hx hc.1.le (by linarith [hc.2])
      rw [he] at hh
      have H' := (le_div_iff₀ (sub_pos.mpr h)).mp hh
      linarith only [H']
    · simp
    · obtain ⟨c,hc,he⟩ := slope h
      have hh := hmono (by linarith [hc.1]) hc.2.le hx1
      rw [he] at hh
      have H' := (div_le_iff₀ (sub_pos.mpr h)).mp hh
      nlinarith only [H']
  dsimp [H,Hd] at ht
  nlinarith only [ht]

/-- Exact rounding variance bound for three bins. -/
def interRoundedScore (p : ℝ) (m a : ℕ) : ℝ :=
  (3-(a%3:ℕ):ℝ)*interF p ((a/3:ℕ)/(m:ℝ))+
    ((a%3:ℕ):ℝ)*interF p (((a/3:ℕ):ℝ)+1)/(1:ℝ)

-- An explicit definition avoids any precedence ambiguity in the normalized second bin.
def interRoundCost (p : ℝ) (m a : ℕ) : ℝ :=
  (3-((a%3:ℕ):ℝ))*interF p (((a/3:ℕ):ℝ)/m)+
    (((a%3:ℕ):ℝ))*interF p ((((a/3:ℕ):ℝ)+1)/m)

theorem interRoundCost_upper {m a : ℕ} {p : ℝ} (hm : 6 ≤ m) (ha : a ≤ m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    interRoundCost p m a ≤ 3*interF p ((a:ℝ)/(3*m))+32/(m:ℝ)^2 := by
  let d := a/3
  let e := a%3
  let u : ℝ := (d:ℝ)/m
  let v : ℝ := ((d:ℝ)+1)/m
  let mu : ℝ := (a:ℝ)/(3*m)
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have he : e<3 := Nat.mod_lt _ (by omega)
  have hsum : 3*d+e=a := by dsimp [d,e]; omega
  have hsumR : 3*(d:ℝ)+(e:ℝ)=a := by exact_mod_cast hsum
  have hd : 2*(d+1) ≤ m := by omega
  have hdR : 2*((d:ℝ)+1) ≤ m := by exact_mod_cast hd
  have haR : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hm0 : 0 ≤ mu := by dsimp [mu]; positivity
  have hv1 : v ≤ 1/2 := by
    dsimp [v]
    apply (div_le_iff₀ hmR).mpr
    linarith only [hdR]
  have hu1 : u ≤ 1/2 := ((div_le_div_iff_of_pos_right hmR).mpr
    (show (d:ℝ) ≤ d+1 by linarith)).trans hv1
  have hm1 : mu ≤ 1/2 := by
    dsimp [mu]
    apply (div_le_iff₀ (show 0<3*(m:ℝ) by positivity)).mpr
    linarith only [haR,hmR]
  have de0 : u-mu=-(e:ℝ)/(3*m) := by
    dsimp [u,mu]
    rw [←hsumR]
    field_simp [hmR.ne'] <;> ring
  have de1 : v-mu=(3-(e:ℝ))/(3*m) := by
    dsimp [v,mu]
    rw [←hsumR]
    field_simp [hmR.ne'] <;> ring
  have hmean : (3-(e:ℝ))*(u-mu)+(e:ℝ)*(v-mu)=0 := by
    rw [de0,de1]; ring
  have hvar : (3-(e:ℝ))*(u-mu)^2+(e:ℝ)*(v-mu)^2=
      (e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2) := by
    rw [de0,de1]
    field_simp [hmR.ne'] <;> ring
  have henum : (e:ℝ)*(3-(e:ℝ)) ≤ 2 := by
    have hh : e=0∨e=1∨e=2 := by omega
    rcases hh with h|h|h <;> rw [h] <;> norm_num
  have heR : (e:ℝ) ≤ 3 := by exact_mod_cast he.le
  have h0 := mul_le_mul_of_nonneg_left (interF_tangent_upper hp hp3 hm0 hm1 hu hu1)
    (show 0 ≤ 3-(e:ℝ) by linarith)
  have h1 := mul_le_mul_of_nonneg_left (interF_tangent_upper hp hp3 hm0 hm1 hv hv1)
    (show 0 ≤ (e:ℝ) by positivity)
  have H := add_le_add h0 h1
  have RHS : (3-(e:ℝ))*(interF p mu+interD p mu*(u-mu)+48*(u-mu)^2)+
      (e:ℝ)*(interF p mu+interD p mu*(v-mu)+48*(v-mu)^2)=
      3*interF p mu+48*((e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2)) := by
    calc
      _ = 3*interF p mu+interD p mu*((3-(e:ℝ))*(u-mu)+(e:ℝ)*(v-mu))+
          48*((3-(e:ℝ))*(u-mu)^2+(e:ℝ)*(v-mu)^2) := by ring
      _ = _ := by rw [hmean,hvar,mul_zero,add_zero]
  rw [RHS] at H
  have herr : 48*((e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2)) ≤ 32/(m:ℝ)^2 := by
    have hh := div_le_div_of_nonneg_right henum (show 0 ≤ 3*(m:ℝ)^2 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤48 by norm_num)
    convert hh' using 1
    field_simp [hmR.ne'] <;> ring
  change (3-(e:ℝ))*interF p u+(e:ℝ)*interF p v ≤ 3*interF p mu+32/(m:ℝ)^2
  linarith only [H,herr]

/-- Uniform first derivative bound for the one half-unit enlargement
needed at odd m. -/
lemma interF_lipschitz_upper {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    interF p y ≤ interF p x+12*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl|hlt
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (interF p) (interD p) hlt
    (fun t _=>(interF_deriv (by linarith : 1 ≤ p) t).continuousAt.continuousWithinAt)
    (fun t _=>interF_deriv (by linarith : 1 ≤ p) t)
  have hbase := interBase_bounds (x:=c) (by linarith [hc.1]) (by linarith [hc.2])
  have hpow := Real.rpow_le_one hbase.1 hbase.2 (show 0 ≤ p-1 by linarith)
  have hc0 : 0<c := by linarith [hc.1]
  have hc1 : c<1/2 := by linarith [hc.2]
  have hfac : 4*(1-2*c)*p ≤ 12 := by
    have H := mul_le_mul_of_nonneg_right (show 4*(1-2*c) ≤ 4 by linarith) (show 0 ≤ p by linarith)
    linarith only [H,hp3]
  have hD : interD p c ≤ 12 := by
    unfold interD
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ 1-2*c by linarith)) (by linarith))).trans (by simpa using hfac)
  rw [he] at hD
  have H := (div_le_iff₀ (sub_pos.mpr hlt)).mp hD
  linarith only [H]

#print axioms interD_deriv
#print axioms interDD_upper
#print axioms interF_tangent_upper
#print axioms interRoundCost_upper
#print axioms interF_lipschitz_upper
end
end SparsePartition.RealPower
