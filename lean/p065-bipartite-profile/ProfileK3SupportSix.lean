import ProfileRealPower
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SparsePartition.RealPower
noncomputable section
open Set

-- All arguments in this module are normalized by the positive part size.
def quarter : ℝ := 1/4
def half : ℝ := 1/2

lemma quarter_pos : 0 < quarter := by norm_num [quarter]
lemma half_pos : 0 < half := by norm_num [half]
lemma g_quarter : g 1 quarter = 3/16 := by norm_num [g,quarter]
lemma g_half : g 1 half = 1/4 := by norm_num [g,half]
lemma g_nonneg_norm {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ g 1 x :=
  mul_nonneg hx (sub_nonneg.mpr hx')

-- MVT in real arithmetic, including zero and the low endpoint.
lemma normalized_mvt {p a b : ℝ} (hp : 1 ≤ p) (hab : a < b) :
    ∃ c ∈ Ioo a b, D 1 p c = (F 1 p b - F 1 p a)/(b-a) := by
  exact exists_hasDerivAt_eq_slope (F 1 p) (D 1 p) hab
    (fun x _ => (first_deriv (m:=1) hp x).continuousAt.continuousWithinAt)
    (fun x _ => first_deriv hp x)

lemma D_zero_six {p : ℝ} (hp : 6 ≤ p) : D 1 p 0 = 0 := by
  simp [D,g,Real.zero_rpow (show p-1≠0 by linarith)]

lemma D_nonneg_norm {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hx' : x ≤ half) :
    0 ≤ D 1 p x := by
  unfold D
  exact mul_nonneg (mul_nonneg (by linarith [show half=(1:ℝ)/2 from rfl]) (by linarith))
    (Real.rpow_nonneg (g_nonneg_norm hx (by linarith [show half=(1:ℝ)/2 from rfl])) _)

lemma DD_quarter_nonneg {p x : ℝ} (hp : 6 ≤ p) (hx : 0 < x) (hx' : x ≤ quarter) :
    0 ≤ DD 1 p x := by
  have hq := Q_anti (m:=1) (show 1≤p by linarith) hx' (by norm_num [quarter])
  have hval : Q 1 p quarter = p/4-5/8 := by rw [Q,g_quarter]; ring
  rw [hval] at hq
  exact mul_nonneg
    (le_of_lt (DD_factor_pos (m:=1) (show 1≤p by linarith) hx
      (by linarith [show quarter=(1:ℝ)/4 from rfl])))
    (by linarith)

lemma D_mono_quarter {p a b : ℝ} (hp : 6 ≤ p) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ quarter) : D 1 p a ≤ D 1 p b := by
  rcases eq_or_lt_of_le hab with rfl|hab
  · exact le_rfl
  rcases eq_or_lt_of_le ha with rfl|ha
  · rw [D_zero_six hp]
    exact D_nonneg_norm (by linarith) (by linarith) (by linarith [show quarter=(1:ℝ)/4 from rfl,
      show half=(1:ℝ)/2 from rfl])
  · have hc : ContinuousOn (D 1 p) (Icc a b) := by
      intro x hx
      exact (second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl])).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (D 1 p) (DD 1 p) hab hc
      (fun x hx => second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl]))
    have hh := DD_quarter_nonneg (x:=c) hp (by linarith [hc'.1]) (by linarith [hc'.2])
    rw [he] at hh
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mp hh
    linarith

def tangent (p a x : ℝ) : ℝ := F 1 p a + (x-a)*D 1 p a

lemma tangent_quarter {p a x : ℝ} (hp : 6 ≤ p)
    (ha : 0≤a) (ha' : a≤quarter) (hx : 0≤x) (hx' : x≤quarter) :
    tangent p a x ≤ F 1 p x := by
  rcases lt_trichotomy x a with h|rfl|h
  · obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hd := D_mono_quarter hp (by linarith [hc.1]) hc.2.le ha'
    rw [he] at hd
    have hs := (div_le_iff₀ (sub_pos.mpr h)).mp hd
    unfold tangent
    linarith
  · simp [tangent]
  · obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hd := D_mono_quarter hp ha hc.1.le (by linarith [hc.2])
    rw [he] at hd
    have hs := (le_div_iff₀ (sub_pos.mpr h)).mp hd
    unfold tangent
    linarith

lemma tangent_half_mono {p a : ℝ} (hp : 6 ≤ p) (ha : 0≤a) (ha' : a≤quarter) :
    tangent p a half ≤ tangent p quarter half := by
  have h1 := tangent_quarter hp ha ha' quarter_pos.le le_rfl
  have h2 := D_mono_quarter hp ha ha' le_rfl
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤half-quarter by norm_num [half,quarter])
  unfold tangent at h1 ⊢
  linarith

-- Endpoint inequality: for all real p≥6, not just integer p.
lemma quarter_ratio {p : ℝ} (hp : 6≤p) :
    1+2*p/3 ≤ (4/3:ℝ)^p := by
  have hb : 0<(4/3:ℝ) := by norm_num
  have hlog := Real.one_sub_inv_le_log_of_pos hb
  have hlog' : (1/4:ℝ)≤Real.log (4/3:ℝ) := by
    convert hlog using 1 <;> norm_num
  have hmul := mul_le_mul_of_nonneg_left hlog' (show 0≤p-6 by linarith)
  have hexp := Real.add_one_le_exp ((p-6)*Real.log (4/3:ℝ))
  have hpow : (4/3:ℝ)^(p-6) = Real.exp ((p-6)*Real.log (4/3:ℝ)) := by
    rw [Real.rpow_def_of_pos hb,mul_comm]
  have hbound : 1+(p-6)/4 ≤ (4/3:ℝ)^(p-6) := by rw [hpow]; linarith
  have h6 : (4/3:ℝ)^(6:ℝ) = (4096/729:ℝ) := by
    rw [show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have heq : (4/3:ℝ)^p = (4096/729:ℝ)*(4/3:ℝ)^(p-6) := by
    calc
      (4/3:ℝ)^p = (4/3:ℝ)^((6:ℝ)+(p-6)) := by congr 1 <;> ring
      _ = (4/3:ℝ)^(6:ℝ)*(4/3:ℝ)^(p-6) := Real.rpow_add hb _ _
      _ = _ := by rw [h6]
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0≤(4096/729:ℝ) by norm_num)]

lemma quarter_tangent_half {p : ℝ} (hp : 6≤p) :
    tangent p quarter half ≤ F 1 p half := by
  have hg : 0<(3/16:ℝ) := by norm_num
  have hpow : (3/16:ℝ)^(p-1)*(3/16:ℝ) = (3/16:ℝ)^p := by
    calc
      (3/16:ℝ)^(p-1)*(3/16:ℝ) = (3/16:ℝ)^(p-1)*(3/16:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (3/16:ℝ)^((p-1)+1) := (Real.rpow_add hg _ _).symm
      _ = (3/16:ℝ)^p := by congr 1 <;> ring
  -- Isolate the p−1 factor rather than introducing an arbitrary real division.
  have he : tangent p quarter half = (1+2*p/3)*(3/16:ℝ)^p := by
    unfold tangent F D
    rw [g_quarter]
    unfold quarter half
    nlinarith only [hpow,congrArg (fun q : ℝ => p*q) hpow]
  have hhalf : F 1 p half = (4/3:ℝ)^p*(3/16:ℝ)^p := by
    unfold F
    rw [g_half,←Real.mul_rpow (by norm_num : 0≤(4/3:ℝ)) (by norm_num : 0≤(3/16:ℝ))]
    congr 1 <;> norm_num
  rw [he,hhalf]
  exact mul_le_mul_of_nonneg_right (quarter_ratio hp) (Real.rpow_nonneg hg.le _)

-- Supporting line on the WHOLE low domain, not just convex neighborhood.
theorem tangent_support_six {p a x : ℝ} (hp : 6≤p)
    (ha : 0≤a) (ha' : a≤quarter) (hx : 0≤x) (hx' : x≤half) :
    tangent p a x ≤ F 1 p x := by
  by_cases hxq : x≤quarter
  · exact tangent_quarter hp ha ha' hx hxq
  rcases eq_or_lt_of_le ha with rfl|ha0
  · simp only [tangent,zero_cost (show 1≤p by linarith),D_zero_six hp,mul_zero,add_zero]
    exact Real.rpow_nonneg (g_nonneg_norm hx (by linarith [show half=(1:ℝ)/2 from rfl])) _
  have hend := (tangent_half_mono hp ha ha').trans (quarter_tangent_half hp)
  by_contra! hbad
  have hax : a<x := by linarith
  have hxh : x<half := by
    by_contra! hn
    have he : x=half := le_antisymm hx' hn
    rw [he] at hbad
    exact (not_lt_of_ge hend) hbad
  obtain ⟨u,hu,heu⟩ := normalized_mvt (show 1≤p by linarith) hax
  obtain ⟨v,hv,hev⟩ := normalized_mvt (show 1≤p by linarith) hxh
  have hdrop : D 1 p u < D 1 p a := by
    rw [heu]
    apply (div_lt_iff₀ (sub_pos.mpr hax)).mpr
    unfold tangent at hbad
    linarith
  have hrise : D 1 p a < D 1 p v := by
    rw [hev]
    apply (lt_div_iff₀ (sub_pos.mpr hxh)).mpr
    unfold tangent at hend hbad
    linarith
  have hprop := first_nonincrease_propagates (m:=1) (show 1≤p by linarith)
    ha0 hu.1 (by linarith [hu.2,hv.1] : u≤v)
    (by linarith [hv.2,show half=(1:ℝ)/2 from rfl]) hdrop.le
  linarith

-- A finite-grid secant supporting all other grid points. The condition
-- x≤a ∨ b≤x is true at all integer nodes when a,b are adjacent.
theorem secant_support_six {p a b x : ℝ} (hp : 6≤p)
    (ha : 0≤a) (hab : a<b) (hb : b≤quarter)
    (hx : 0≤x) (hx' : x≤half) (hgrid : x≤a ∨ b≤x) :
    F 1 p a + (x-a)*((F 1 p b-F 1 p a)/(b-a)) ≤ F 1 p x := by
  obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) hab
  have hda := D_mono_quarter hp ha hc.1.le (by linarith [hc.2])
  have hdb := D_mono_quarter hp (by linarith [hc.1]) hc.2.le hb
  rw [he] at hda hdb
  rcases hgrid with hxA|hxB
  · have hn := mul_le_mul_of_nonpos_left hda (sub_nonpos.mpr hxA)
    have hh := tangent_support_six hp ha (hab.le.trans hb) hx hx'
    unfold tangent at hh
    linarith
  · have hs : (b-a)*((F 1 p b-F 1 p a)/(b-a))=F 1 p b-F 1 p a := by
      field_simp [ne_of_gt (sub_pos.mpr hab)]
    have hn := mul_le_mul_of_nonneg_left hdb (sub_nonneg.mpr hxB)
    have hh := tangent_support_six hp (ha.trans hab.le) hb hx hx'
    unfold tangent at hh
    linarith [show (x-a)*((F 1 p b-F 1 p a)/(b-a)) =
      (x-b)*((F 1 p b-F 1 p a)/(b-a))+(b-a)*((F 1 p b-F 1 p a)/(b-a)) by ring]

#print axioms tangent_support_six
#print axioms secant_support_six

end
end SparsePartition.RealPower
