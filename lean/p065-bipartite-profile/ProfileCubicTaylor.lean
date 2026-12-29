import ProfileCubicCentral

namespace SparsePartition.RealPower
noncomputable section
open Set

def cubicDD (x : ℝ) : ℝ := 6*g 1 x-30*(g 1 x)^2

lemma cubic_D_deriv (x : ℝ) : HasDerivAt (D 1 3) (cubicDD x) x := by
  have ha : HasDerivAt (fun y:ℝ=>(1-2*y)*3) (-6) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul (2:ℝ))).mul_const (3:ℝ)
      using 1 <;> simp <;> ring
  have hb := (g_deriv 1 x).pow 2
  convert ha.mul hb using 1
  · funext y
    simp only [D,show (3:ℝ)-1=(2:ℕ) by norm_num,Real.rpow_natCast] <;> rfl
  · unfold cubicDD g
    norm_num <;> ring

lemma cubic_DD_bound (x : ℝ) : cubicDD x≤3/10 := by
  unfold cubicDD
  nlinarith only [sq_nonneg (g 1 x-1/10)]

lemma cubic_D_growth {a b : ℝ} (hab : a<b) :
    D 1 3 b-D 1 3 a≤(3/10)*(b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (D 1 3) cubicDD hab
    (fun x _=>(cubic_D_deriv x).continuousAt.continuousWithinAt) (fun x _=>cubic_D_deriv x)
  have h := cubic_DD_bound c
  rw [he] at h
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp h

def cubicModified (x : ℝ) : ℝ := F 1 3 x-3*x^2/20
def cubicModifiedD (x : ℝ) : ℝ := D 1 3 x-3*x/10

lemma cubicModified_deriv (x : ℝ) : HasDerivAt cubicModified (cubicModifiedD x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (3/20:ℝ))
  convert (first_deriv (m:=1) (p:=3) (by norm_num) x).sub h using 1
  · funext y
    change F 1 3 y-3*y^2/20=F 1 3 y-(3/20)*y^2
    ring
  · unfold cubicModifiedD
    norm_num
    ring

lemma cubicModifiedD_anti {a b : ℝ} (h : a≤b) : cubicModifiedD b≤cubicModifiedD a := by
  rcases eq_or_lt_of_le h with rfl|h
  · exact le_rfl
  · have hh := cubic_D_growth h
    unfold cubicModifiedD
    linarith

-- Exact quadratic upper support from global second derivative <=3/10.
-- The modified function is concave; MVT proves its tangent supports from above.
theorem cubic_taylor_upper (u x : ℝ) :
    F 1 3 x≤F 1 3 u+D 1 3 u*(x-u)+(3/20)*(x-u)^2 := by
  have hmvt (a b : ℝ) (h : a<b) :
      ∃ c∈Ioo a b,cubicModifiedD c=(cubicModified b-cubicModified a)/(b-a) := by
    exact exists_hasDerivAt_eq_slope cubicModified cubicModifiedD h
      (fun x _=>(cubicModified_deriv x).continuousAt.continuousWithinAt)
      (fun x _=>cubicModified_deriv x)
  rcases lt_trichotomy u x with h|h|h
  · obtain ⟨c,hc,he⟩ := hmvt u x h
    have hh := cubicModifiedD_anti hc.1.le
    rw [he] at hh
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    unfold cubicModifiedD cubicModified at h'
    linarith only [h']
  · subst x
    simp
  · obtain ⟨c,hc,he⟩ := hmvt x u h
    have hh := cubicModifiedD_anti hc.2.le
    rw [he] at hh
    have h' := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    unfold cubicModifiedD cubicModified at h'
    linarith only [h']

-- Exact weighted rounding: the affine term cancels and sum of squared
-- deviations is e*(3-e)/(3*m^2) <= 2/(3*m^2).
theorem cubic_rounded_three_upper {m a : ℕ} (hm : 2≤m) (ha : a≤m) :
    threeBalanced 3 m a≤partScale 3 m *
      (3*F 1 3 ((a:ℝ)/(3*m))+1/(10*(m:ℝ)^2)) := by
  let d := a/3
  let e := a%3
  let μ := (a:ℝ)/(3*m)
  let x0 := (d:ℝ)/m
  let x1 := ((d:ℝ)+1)/m
  let w := (3-e:ℕ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hmass : (a:ℝ)=3*(d:ℝ)+(e:ℝ) := by
    exact_mod_cast (show a=3*d+e by dsimp [d,e]; omega)
  have hw : (w:ℝ)=3-(e:ℝ) := by dsimp [w]; rw [Nat.cast_sub he.le]; norm_num
  have h0 : x0-μ=-(e:ℝ)/(3*m) := by
    dsimp [x0,μ]
    field_simp [hmR.ne'] <;> linarith
  have h1 : x1-μ=(3-(e:ℝ))/(3*m) := by
    dsimp [x1,μ]
    field_simp [hmR.ne'] <;> linarith
  have hcancel : (w:ℝ)*(x0-μ)+(e:ℝ)*(x1-μ)=0 := by
    rw [h0,h1,hw]
    ring
  have hsq : (w:ℝ)*(x0-μ)^2+(e:ℝ)*(x1-μ)^2=(e:ℝ)*(3-e)/(3*(m:ℝ)^2) := by
    rw [h0,h1,hw]
    field_simp [hmR.ne'] <;> ring
  have hnum : (e:ℝ)*(3-e)≤2 := by
    have hcases : e=0∨e=1∨e=2 := by omega
    rcases hcases with h|h|h <;> rw [h] <;> norm_num
  have hsq' : (w:ℝ)*(x0-μ)^2+(e:ℝ)*(x1-μ)^2≤2/(3*(m:ℝ)^2) := by
    rw [hsq]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr hnum
  have ht0 := mul_le_mul_of_nonneg_left (cubic_taylor_upper μ x0) (show 0≤(w:ℝ) by positivity)
  have ht1 := mul_le_mul_of_nonneg_left (cubic_taylor_upper μ x1) (show 0≤(e:ℝ) by positivity)
  have hcmul := congrArg (fun z:ℝ=>D 1 3 μ*z) hcancel
  have hsqmul := mul_le_mul_of_nonneg_left hsq' (show (0:ℝ)≤3/20 by norm_num)
  have hE : (3/20:ℝ)*(2/(3*(m:ℝ)^2))=1/(10*(m:ℝ)^2) := by
    field_simp [hmR.ne'] <;> ring
  rw [hE] at hsqmul
  have h : (w:ℝ)*F 1 3 x0+(e:ℝ)*F 1 3 x1≤3*F 1 3 μ+1/(10*(m:ℝ)^2) := by
    rw [hw] at ht0 hcmul hsqmul ⊢
    linarith only [ht0,ht1,hcmul,hsqmul]
  have hd : d≤m := by dsimp [d]; omega
  have hd' : d+1≤m := by dsimp [d]; omega
  change (w:ℝ)*F m 3 d+(e:ℝ)*F m 3 ((d:ℝ)+1)≤_
  have hdcast : (d:ℝ)+1=((d+1:ℕ):ℝ) := by push_cast; ring
  rw [hdcast,normalized_cost (by omega) hd,normalized_cost (by omega) hd']
  have hmul := mul_le_mul_of_nonneg_left h (partScale_pos (p:=3) (show 0<m by omega)).le
  dsimp [x0,x1,μ] at hmul
  push_cast
  linarith only [hmul]

#print axioms cubic_taylor_upper
#print axioms cubic_rounded_three_upper
end
end SparsePartition.RealPower
