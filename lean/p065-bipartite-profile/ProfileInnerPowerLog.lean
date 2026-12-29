import ProfileMiddlePowerThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SparsePartition.RealPower
noncomputable section
open Set

def innerCurveRatio (A u : ℝ) : ℝ :=
  (1/2)*((1-u^2)/(A^2-u^2))*(((2*A+1)^2-u^2)/(2*A+1+u^2))

def innerCurveCutoff (A : ℝ) : ℝ := 1+(2*A+1)/(2*A^2)

lemma innerCurveRatio_zero {A : ℝ} (hA : 1≤A) :
    innerCurveRatio A 0=innerCurveCutoff A-1 := by
  have hA0 : A≠0 := by linarith
  have hC0 : 2*A+1≠0 := by linarith
  unfold innerCurveRatio innerCurveCutoff
  field_simp [hA0,hC0] <;> ring

lemma innerCurveRatio_strict {A s t : ℝ}
    (hA : 1≤A) (hs : 0≤s) (hst : s< t) (ht : t<1) :
    innerCurveRatio A t< innerCurveRatio A s := by
  let C : ℝ := 2*A+1
  have hC : 3≤C := by dsimp [C]; linarith
  have hC0 : 0< C := by linarith
  have ht0 : 0< t := hs.trans_lt hst
  have hs1 := hst.trans ht
  have hd : 0< t^2-s^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hst) (show 0< t+s by linarith)]
  have hAs : 0< A^2-s^2 := by
    nlinarith only [mul_pos (show 0< A-s by linarith) (show 0< A+s by linarith)]
  have hAt : 0< A^2-t^2 := by
    nlinarith only [mul_pos (show 0< A-t by linarith) (show 0< A+t by linarith)]
  have h1s : 0<1-s^2 := by
    nlinarith only [mul_pos (show 0<1-s by linarith) (show 0<1+s by linarith)]
  have h1t : 0<1-t^2 := by
    nlinarith only [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  have hCs : 0< C+s^2 := by positivity
  have hCt : 0< C+t^2 := by positivity
  have hCns : 0< C^2-s^2 := by
    nlinarith only [mul_pos (show 0< C-s by linarith) (show 0< C+s by linarith)]
  have hCnt : 0< C^2-t^2 := by
    nlinarith only [mul_pos (show 0< C-t by linarith) (show 0< C+t by linarith)]
  have hA2 : 0≤A^2-1 := by
    nlinarith only [mul_nonneg (show 0≤A-1 by linarith) (show 0≤A+1 by linarith)]
  have hC2 : 0< C^2+C := add_pos (pow_pos hC0 2) hC0
  have hfirst : (1-t^2)/(A^2-t^2)≤(1-s^2)/(A^2-s^2) := by
    apply (div_le_div_iff₀ hAt hAs).mpr
    nlinarith only [mul_nonneg hd.le hA2]
  have hsecond : (C^2-t^2)/(C+t^2)<(C^2-s^2)/(C+s^2) := by
    apply (div_lt_div_iff₀ hCt hCs).mpr
    nlinarith only [mul_pos hd hC2]
  have hfpos := div_pos h1s hAs
  have hswap := (mul_le_mul_of_nonneg_right hfirst (div_pos hCnt hCt).le).trans_lt
    (mul_lt_mul_of_pos_left hsecond hfpos)
  unfold innerCurveRatio
  change (1/2)*((1-t^2)/(A^2-t^2))*((C^2-t^2)/(C+t^2)) <
    (1/2)*((1-s^2)/(A^2-s^2))*((C^2-s^2)/(C+s^2))
  rw [mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left hswap (by norm_num)

def innerLogL (A u : ℝ) : ℝ := Real.log (A+u)-Real.log (A-u)

def innerLogR (A u : ℝ) : ℝ :=
  Real.log (1+u)-Real.log (1-u)+Real.log (2*A+1-u)-Real.log (2*A+1+u)

def innerLogRD (A u : ℝ) : ℝ :=
  2/(1-u^2)-2*(2*A+1)/((2*A+1)^2-u^2)

def innerLogH (A p u : ℝ) : ℝ := innerLogL A u-(p-1)*innerLogR A u

def innerLogHD (A p u : ℝ) : ℝ :=
  2*A/(A^2-u^2)-(p-1)*innerLogRD A u

lemma innerLogH_zero (A p : ℝ) : innerLogH A p 0=0 := by
  simp [innerLogH,innerLogL,innerLogR]

lemma innerLogRD_pos {A u : ℝ} (hA : 1≤A) (hu : 0≤u) (hu1 : u<1) :
    0< innerLogRD A u := by
  let C : ℝ := 2*A+1
  have hC : 3≤C := by dsimp [C]; linarith
  have hC0 : 0< C := by linarith
  have h1 : 0<1-u^2 := by
    nlinarith only [mul_pos (show 0<1-u by linarith) (show 0<1+u by linarith)]
  have h2 : 0< C^2-u^2 := by
    nlinarith only [mul_pos (show 0< C-u by linarith) (show 0< C+u by linarith)]
  unfold innerLogRD
  change 0<2/(1-u^2)-2*C/(C^2-u^2)
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ h2 h1).mpr
  have h : 0<(C-1)*(C+u^2) :=
    mul_pos (by linarith) (by positivity)
  nlinarith only [h]

lemma innerLogHD_eq {A p u : ℝ} (hA : 1≤A) (hu : 0≤u) (hu1 : u<1) :
    innerLogHD A p u=innerLogRD A u*(innerCurveRatio A u-(p-1)) := by
  let C : ℝ := 2*A+1
  have hC : 3≤C := by dsimp [C]; linarith
  have hC0 : 0< C := by linarith
  have h1 : 0<1-u^2 := by
    nlinarith only [mul_pos (show 0<1-u by linarith) (show 0<1+u by linarith)]
  have h2 : 0< A^2-u^2 := by
    nlinarith only [mul_pos (show 0< A-u by linarith) (show 0< A+u by linarith)]
  have h3 : 0< C^2-u^2 := by
    nlinarith only [mul_pos (show 0< C-u by linarith) (show 0< C+u by linarith)]
  have h4 : 0< C+u^2 := by positivity
  unfold innerLogHD innerLogRD innerCurveRatio
  dsimp [C] at h3 h4
  field_simp [h1.ne',h2.ne',h3.ne',h4.ne'] <;> ring

lemma innerLogHD_deriv {A p u : ℝ} (hA : 1≤A) (hu : 0≤u) (hu1 : u<1) :
    HasDerivAt (innerLogH A p) (innerLogHD A p u) u := by
  have h1 := ((hasDerivAt_const u A).add (hasDerivAt_id u)).log (show A+u≠0 by linarith)
  have h2 := ((hasDerivAt_const u A).sub (hasDerivAt_id u)).log (show A-u≠0 by linarith)
  have h3 := ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).log (show 1+u≠0 by linarith)
  have h4 := ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).log (show 1-u≠0 by linarith)
  have h5 := ((hasDerivAt_const u (2*A+1)).sub (hasDerivAt_id u)).log (show 2*A+1-u≠0 by linarith)
  have h6 := ((hasDerivAt_const u (2*A+1)).add (hasDerivAt_id u)).log (show 2*A+1+u≠0 by linarith)
  convert (h1.sub h2).sub ((((h3.sub h4).add h5).sub h6).const_mul (p-1)) using 1
  · funext x
    rfl
  · simp [innerLogHD,innerLogRD]
    have hA2 : A^2-u^2≠0 := ne_of_gt (by nlinarith only [mul_pos (show 0<A-u by linarith) (show 0<A+u by linarith)])
    have h12 : 1-u^2≠0 := ne_of_gt (by nlinarith only [mul_pos (show 0<1-u by linarith) (show 0<1+u by linarith)])
    have hC2 : (2*A+1)^2-u^2≠0 := ne_of_gt (by nlinarith only [mul_pos (show 0<2*A+1-u by linarith) (show 0<2*A+1+u by linarith)])
    field_simp [show A+u≠0 by linarith,show A-u≠0 by linarith,
      show (1:ℝ)+u≠0 by linarith,show (1:ℝ)-u≠0 by linarith,
      show 2*A+1-u≠0 by linarith,show 2*A+1+u≠0 by linarith,hA2,h12,hC2] <;> ring

lemma innerLog_slope {A p s t : ℝ} (hA : 1≤A) (hs : 0≤s) (hst : s< t) (ht : t<1) :
    ∃ c∈Ioo s t, innerLogHD A p c=(innerLogH A p t-innerLogH A p s)/(t-s) := by
  have hc : ContinuousOn (innerLogH A p) (Icc s t) := by
    intro x hx
    exact (innerLogHD_deriv hA (hs.trans hx.1) (hx.2.trans_lt ht)).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_slope (innerLogH A p) (innerLogHD A p) hst hc
    (fun x hx=>innerLogHD_deriv hA (hs.trans hx.1.le) (hx.2.trans ht))

theorem innerLog_negative_propagates {A p s t : ℝ} (hA : 1≤A)
    (hs : 0< s) (hst : s< t) (ht : t<1) (h : innerLogH A p s≤0) :
    innerLogH A p t<0 := by
  obtain ⟨c,hc,hce⟩ := innerLog_slope (A:=A) (p:=p) hA (s:=0) le_rfl hs (hst.trans ht)
  rw [innerLogH_zero,sub_zero,sub_zero] at hce
  have hd : innerLogHD A p c≤0 := by
    rw [hce]
    exact div_nonpos_of_nonpos_of_nonneg h hs.le
  rw [innerLogHD_eq hA hc.1.le (hc.2.trans (hst.trans ht))] at hd
  have hq : innerCurveRatio A c≤p-1 := by
    have hp := innerLogRD_pos hA hc.1.le (hc.2.trans (hst.trans ht))
    by_contra! hn
    exact (not_lt_of_ge hd) (mul_pos hp (sub_pos.mpr hn))
  obtain ⟨z,hz,hze⟩ := innerLog_slope (A:=A) (p:=p) hA hs.le hst ht
  have hqz := (innerCurveRatio_strict hA hc.1.le (hc.2.trans hz.1) (hz.2.trans ht)).trans_le hq
  have hdz : innerLogHD A p z<0 := by
    rw [innerLogHD_eq hA (hs.trans hz.1).le (hz.2.trans ht)]
    exact mul_neg_of_pos_of_neg (innerLogRD_pos hA (hs.trans hz.1).le (hz.2.trans ht))
      (sub_neg.mpr hqz)
  rw [hze] at hdz
  have H := (div_lt_iff₀ (sub_pos.mpr hst)).mp hdz
  linarith only [H,h]

theorem innerLog_high_negative {A p t : ℝ} (hA : 1≤A)
    (hp : innerCurveCutoff A≤p) (ht : 0< t) (ht1 : t<1) :
    innerLogH A p t<0 := by
  obtain ⟨c,hc,hce⟩ := innerLog_slope (A:=A) (p:=p) hA (s:=0) le_rfl ht ht1
  have hq := innerCurveRatio_strict hA (le_refl (0:ℝ)) hc.1 (hc.2.trans ht1)
  rw [innerCurveRatio_zero hA] at hq
  have hdc : innerLogHD A p c<0 := by
    rw [innerLogHD_eq hA hc.1.le (hc.2.trans ht1)]
    exact mul_neg_of_pos_of_neg (innerLogRD_pos hA hc.1.le (hc.2.trans ht1)) (by linarith)
  rw [hce,innerLogH_zero,sub_zero,sub_zero] at hdc
  have H := (div_lt_iff₀ ht).mp hdc
  simpa using H

#print axioms innerCurveRatio_strict
#print axioms innerLogHD_deriv
#print axioms innerLog_negative_propagates
#print axioms innerLog_high_negative
end
end SparsePartition.RealPower
