import ProfileMiddleGlobalTighterDerivative

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- New sharper tangent inequality only where the rounded outer
quota is known to lie, not on the entire half interval. -/
theorem interF_tangent_local_tighter {p x y : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 3/20 ≤ x) (hx1 : x ≤ 1/2) (hy : 3/20 ≤ y) (hy1 : y ≤ 1/2) :
    interF p y ≤ interF p x+interD p x*(y-x)+13*(y-x)^2 := by
  let H : ℝ→ℝ := fun t=>13*t^2-interF p t
  let Hd : ℝ→ℝ := fun t=>26*t-interD p t
  have hder (t : ℝ) : HasDerivAt H (Hd t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (13:ℝ)).sub
      (interF_deriv (by linarith : 1 ≤ p) t) using 1
    · funext u
      change 13*u^2-interF p u=13*u^2-interF p u
      rfl
    · change 26*t-interD p t=13*((2:ℝ)*t^(2-1:ℕ)*1)-interD p t
      norm_num <;> ring
  have hmono {a b : ℝ} (ha : 3/20 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) : Hd a ≤ Hd b := by
    have hi := interD_increment_tighter hp hp3 ha hab hb
    dsimp [Hd]
    linarith
  have slope {a b : ℝ} (hab : a < b) :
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

/-- Sharp rounding error for the existing score, now with the
explicit hypothesis that the auxiliary shore is at least floor(m/2). -/
theorem interRoundCost_local_upper {m a : ℕ} {p : ℝ} (hm : 60 ≤ m)
    (ha : m/2 ≤ a) (ha1 : a ≤ m) (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    interRoundCost p m a ≤ 3*interF p ((a:ℝ)/(3*m))+26/(3*(m:ℝ)^2) := by
  let d := a/3
  let e := a%3
  let u : ℝ := (d:ℝ)/m
  let v : ℝ := ((d:ℝ)+1)/m
  let mu : ℝ := (a:ℝ)/(3*m)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : e<3 := Nat.mod_lt _ (by omega)
  have hsum : 3*d+e=a := by dsimp [d,e]; omega
  have hsumR : 3*(d:ℝ)+(e:ℝ)=a := by exact_mod_cast hsum
  have hd : 2*(d+1) ≤ m := by omega
  have hdlo : 3*m ≤ 20*d := by omega
  have hdR : 2*((d:ℝ)+1) ≤ m := by exact_mod_cast hd
  have hdloR : 3*(m:ℝ) ≤ 20*(d:ℝ) := by exact_mod_cast hdlo
  have haR : (a:ℝ) ≤ m := by exact_mod_cast ha1
  have hu : 3/20 ≤ u := by
    dsimp [u]
    exact (le_div_iff₀ hmR).mpr (by linarith only [hdloR])
  have huv : u ≤ v := (div_le_div_iff_of_pos_right hmR).mpr (by linarith)
  have hmean0 : u ≤ mu := by
    dsimp [u,mu]
    have hh : (d:ℝ) ≤ (a:ℝ)/3 := by apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr; linarith [hsumR,show 0 ≤ (e:ℝ) by positivity]
    rw [show (a:ℝ)/(3*m)=((a:ℝ)/3)/m by ring]
    exact (div_le_div_iff_of_pos_right hmR).mpr hh
  have hv : 3/20 ≤ v := hu.trans huv
  have hm0 : 3/20 ≤ mu := hu.trans hmean0
  have hv1 : v ≤ 1/2 := by
    dsimp [v]; exact (div_le_iff₀ hmR).mpr (by linarith only [hdR])
  have hu1 : u ≤ 1/2 := huv.trans hv1
  have hm1 : mu ≤ 1/2 := by
    dsimp [mu]
    exact (div_le_iff₀ (show 0 < 3*(m:ℝ) by positivity)).mpr (by linarith only [haR,hmR])
  have de0 : u-mu=-(e:ℝ)/(3*m) := by
    dsimp [u,mu]; rw [←hsumR]; field_simp [hmR.ne'] <;> ring
  have de1 : v-mu=(3-(e:ℝ))/(3*m) := by
    dsimp [v,mu]; rw [←hsumR]; field_simp [hmR.ne'] <;> ring
  have hmean : (3-(e:ℝ))*(u-mu)+(e:ℝ)*(v-mu)=0 := by rw [de0,de1]; ring
  have hvar : (3-(e:ℝ))*(u-mu)^2+(e:ℝ)*(v-mu)^2=
      (e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2) := by
    rw [de0,de1]; field_simp [hmR.ne'] <;> ring
  have henum : (e:ℝ)*(3-(e:ℝ)) ≤ 2 := by
    have hh : e=0∨e=1∨e=2 := by omega
    rcases hh with h|h|h <;> rw [h] <;> norm_num
  have heR : (e:ℝ) ≤ 3 := by exact_mod_cast he.le
  have h0 := mul_le_mul_of_nonneg_left (interF_tangent_local_tighter hp hp3 hm0 hm1 hu hu1)
    (show 0 ≤ 3-(e:ℝ) by linarith)
  have h1 := mul_le_mul_of_nonneg_left (interF_tangent_local_tighter hp hp3 hm0 hm1 hv hv1)
    (show 0 ≤ (e:ℝ) by positivity)
  have H := add_le_add h0 h1
  have RHS : (3-(e:ℝ))*(interF p mu+interD p mu*(u-mu)+13*(u-mu)^2)+
      (e:ℝ)*(interF p mu+interD p mu*(v-mu)+13*(v-mu)^2)=
      3*interF p mu+13*((e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2)) := by
    calc
      _ = 3*interF p mu+interD p mu*((3-(e:ℝ))*(u-mu)+(e:ℝ)*(v-mu))+
          13*((3-(e:ℝ))*(u-mu)^2+(e:ℝ)*(v-mu)^2) := by ring
      _ = _ := by rw [hmean,hvar,mul_zero,add_zero]
  rw [RHS] at H
  have herr : 13*((e:ℝ)*(3-(e:ℝ))/(3*(m:ℝ)^2)) ≤ 26/(3*(m:ℝ)^2) := by
    have hh := div_le_div_of_nonneg_right henum (show 0 ≤ 3*(m:ℝ)^2 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 13 by norm_num)
    convert hh' using 1
    ring
  change (3-(e:ℝ))*interF p u+(e:ℝ)*interF p v ≤ 3*interF p mu+26/(3*(m:ℝ)^2)
  linarith only [H,herr]

#print axioms interF_tangent_local_tighter
#print axioms interRoundCost_local_upper
end
end SparsePartition.RealPower
