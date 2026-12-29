import ProfileK3AsymptoticSix
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SparsePartition.RealPower
noncomputable section
open Set Filter
open scoped Topology

lemma phase_alpha_pow {p : ℝ} (hp : 3≤p) : alphaSix p ^ p = 3 := by
  unfold alphaSix
  rw [←Real.rpow_mul (by norm_num : 0≤(3:ℝ))]
  rw [show 1/p*p=1 by field_simp [show p≠0 by linarith],Real.rpow_one]

lemma phase_alpha_bounds {p : ℝ} (hp : 3≤p) :
    1<alphaSix p ∧ alphaSix p≤13/9 := by
  have h0 : 0≤alphaSix p := Real.rpow_nonneg (by norm_num) _
  have hp0 : 0<p := by linarith
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : 0≤(1:ℝ)) h0 hp0).mp
    rw [Real.one_rpow,phase_alpha_pow hp]
    norm_num
  · apply (Real.rpow_le_rpow_iff h0 (by norm_num : 0≤(13/9:ℝ)) hp0).mp
    rw [phase_alpha_pow hp]
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(13/9:ℝ)) hp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hh
    norm_num at hh
    linarith

lemma phase_sigma_bounds {p : ℝ} (hp : 3≤p) : half<sigmaSix p ∧ sigmaSix p<3/4 := by
  obtain ⟨ha,ha'⟩ := phase_alpha_bounds hp
  have hd : 0<9-alphaSix p := by linarith
  unfold sigmaSix
  constructor
  · apply (lt_div_iff₀ hd).mpr
    norm_num [half]
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith

lemma phase_sigma_balance_g {p : ℝ} (hp : 3≤p) :
    g 1 (sigmaSix p) = alphaSix p*g 1 (sigmaSix p/3) := by
  have hd : 9-alphaSix p≠0 := by have := (phase_alpha_bounds hp).2; linarith
  unfold sigmaSix g
  field_simp [hd] <;> ring

lemma phase_sigma_balance {p : ℝ} (hp : 3≤p) :
    F 1 p (sigmaSix p)=3*F 1 p (sigmaSix p/3) := by
  obtain ⟨hs,hs'⟩ := phase_sigma_bounds hp
  obtain ⟨ha,_⟩ := phase_alpha_bounds hp
  unfold F
  rw [phase_sigma_balance_g hp,Real.mul_rpow (by linarith : 0≤alphaSix p)
    (g_nonneg_norm (by linarith [show half=(1:ℝ)/2 from rfl]) (by linarith)),phase_alpha_pow hp]

-- Bernoulli handles every real p≥3 with exact rational constants.
lemma phase_alpha_product {p : ℝ} (hp : 3≤p) : p*(alphaSix p-1)<4/3 := by
  let a := alphaSix p
  obtain ⟨ha,ha'⟩ := phase_alpha_bounds hp
  have ha0 : 0≤a := by dsimp [a]; linarith
  have hpow : (a^(p/3))^(3:ℝ)=3 := by
    rw [←Real.rpow_mul ha0,show p/3*3=p by ring]
    exact phase_alpha_pow hp
  have hlt : a^(p/3)<13/9 := by
    apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg ha0 _) (by norm_num : 0≤(13/9:ℝ))
      (by norm_num : (0:ℝ)<3)).mp
    rw [hpow,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have hb := one_add_mul_self_le_rpow_one_add (s:=a-1) (p:=p/3)
    (by dsimp [a]; linarith) (by linarith)
  rw [show (1+(a-1))=a by ring] at hb
  change p*(a-1)<4/3
  linarith

-- At the complementary crossing coordinate h0=1−sigma,
-- the tangent has strictly smaller height than the actual cost.
lemma phase_cross_tangent_gap {p : ℝ} (hp : 3≤p) :
    tangent p (sigmaSix p/3) (1-sigmaSix p) < F 1 p (1-sigmaSix p) := by
  let a := alphaSix p
  let u := sigmaSix p/3
  let h := 1-sigmaSix p
  obtain ⟨ha,ha'⟩ := phase_alpha_bounds hp
  obtain ⟨hs,hs'⟩ := phase_sigma_bounds hp
  have hA : p*(a-1)<4/3 := phase_alpha_product hp
  have hB : p*(a-1)*(a+3)<4*(3-a) := by
    have h1 := mul_lt_mul_of_pos_right hA (show 0<a+3 by dsimp [a]; linarith)
    dsimp [a] at *
    linarith
  have hd : 0<9-a := by dsimp [a]; linarith
  have hk : p*(1-2*u)*(h-u)<2*g 1 u := by
    have hu : u=(3-a)/(9-a) := by dsimp [u,a,sigmaSix]; ring
    have hh : h=1-3*u := by dsimp [h,u]; ring
    rw [hh,hu]
    unfold g
    field_simp [ne_of_gt hd]
    nlinarith only [hB]
  have hu0 : 0<u := by dsimp [u]; linarith [show half=(1:ℝ)/2 from rfl]
  have hu1 : u<1 := by dsimp [u]; linarith
  have hg : 0<g 1 u := mul_pos hu0 (sub_pos.mpr hu1)
  have hP : (g 1 u)^(p-1)*g 1 u=(g 1 u)^p := by
    calc
      _ = (g 1 u)^(p-1)*(g 1 u)^(1:ℝ) := by rw [Real.rpow_one]
      _ = (g 1 u)^((p-1)+1) := (Real.rpow_add hg _ _).symm
      _ = _ := by congr 1 <;> ring
  have hgap := mul_lt_mul_of_pos_right hk (Real.rpow_pos_of_pos hg (p-1))
  change tangent p u h<F 1 p h
  have hsym : F 1 p h=3*F 1 p u := by
    dsimp [h,u]
    unfold F
    rw [show g 1 (1-sigmaSix p)=g 1 (sigmaSix p) by unfold g; ring]
    exact phase_sigma_balance hp
  rw [hsym]
  unfold tangent D F
  nlinarith only [hgap,hP]

lemma phase_DD_quarter_nonneg {p x : ℝ} (hp : 3≤p) (hx : 0<x) (hx' : x≤quarter) :
    0≤DD 1 p x := by
  have hq := Q_anti (m:=1) (show 1≤p by linarith) hx' (by norm_num [quarter])
  have hv : Q 1 p quarter=p/4-5/8 := by rw [Q,g_quarter]; ring
  rw [hv] at hq
  exact mul_nonneg (le_of_lt (DD_factor_pos (m:=1) (show 1≤p by linarith) hx
      (by linarith [show quarter=(1:ℝ)/4 from rfl]))) (by linarith)

lemma phase_D_mono {p a b : ℝ} (hp : 3≤p) (ha : 0≤a) (hab : a≤b) (hb : b≤quarter) :
    D 1 p a≤D 1 p b := by
  rcases eq_or_lt_of_le hab with rfl|hab
  · exact le_rfl
  rcases eq_or_lt_of_le ha with rfl|ha
  · have h0 : D 1 p 0=0 := by simp [D,g,Real.zero_rpow (show p-1≠0 by linarith)]
    rw [h0]
    exact D_nonneg_norm (by linarith) (by linarith)
      (by linarith [show quarter=(1:ℝ)/4 from rfl,show half=(1:ℝ)/2 from rfl])
  · have hc : ContinuousOn (D 1 p) (Icc a b) := by
      intro x hx
      exact (second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl])).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (D 1 p) (DD 1 p) hab hc
      (fun x hx=>second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl]))
    have hh := phase_DD_quarter_nonneg (p:=p) (x:=c) hp (by linarith [hc'.1]) (by linarith [hc'.2])
    rw [he] at hh
    have h := (le_div_iff₀ (sub_pos.mpr hab)).mp hh
    linarith

lemma phase_tangent_quarter {p a x : ℝ} (hp : 3≤p) (ha : 0≤a) (ha' : a≤quarter)
    (hx : 0≤x) (hx' : x≤quarter) : tangent p a x≤F 1 p x := by
  rcases lt_trichotomy x a with h|rfl|h
  · obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hd := phase_D_mono hp (by linarith [hc.1]) hc.2.le ha'
    rw [he] at hd
    have hs := (div_le_iff₀ (sub_pos.mpr h)).mp hd
    unfold tangent
    linarith
  · simp [tangent]
  · obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hd := phase_D_mono hp ha hc.1.le (by linarith [hc.2])
    rw [he] at hd
    have hs := (le_div_iff₀ (sub_pos.mpr h)).mp hd
    unfold tangent
    linarith

-- If the tangent at v supports the cutoff h, it supports every low
-- coordinate up to h; a single large coordinate is handled separately.
theorem phase_tangent_support {p a v h x : ℝ} (hp : 3≤p)
    (ha : 0≤a) (hav : a≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (hend : tangent p v h≤F 1 p h) (hx : 0≤x) (hxh : x≤h) :
    tangent p a x≤F 1 p x := by
  by_cases hxq : x≤quarter
  · exact phase_tangent_quarter hp ha (hav.trans hv) hx hxq
  rcases eq_or_lt_of_le ha with rfl|ha0
  · have hz : D 1 p 0=0 := by simp [D,g,Real.zero_rpow (show p-1≠0 by linarith)]
    simp only [tangent,zero_cost (show 1≤p by linarith),hz,mul_zero,add_zero]
    exact Real.rpow_nonneg (g_nonneg_norm hx (by linarith [show half=(1:ℝ)/2 from rfl])) _
  have ht := phase_tangent_quarter hp ha (hav.trans hv) (ha.trans hav) hv
  have hD := phase_D_mono hp ha hav hv
  have h' := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hvh)
  have hend' : tangent p a h≤F 1 p h := by
    unfold tangent at ht hend ⊢
    linarith only [ht,hend,h',show (h-a)*D 1 p a=(v-a)*D 1 p a+(h-v)*D 1 p a by ring]
  by_contra! hbad
  have hax : a<x := by linarith
  have hxh' : x<h := by
    by_contra! hnot
    have he : x=h := le_antisymm hxh hnot
    rw [he] at hbad
    exact (not_lt_of_ge hend') hbad
  obtain ⟨c,hc,hec⟩ := normalized_mvt (show 1≤p by linarith) hax
  obtain ⟨d,hd,hed⟩ := normalized_mvt (show 1≤p by linarith) hxh'
  have hdrop : D 1 p c<D 1 p a := by
    rw [hec]
    apply (div_lt_iff₀ (sub_pos.mpr hax)).mpr
    unfold tangent at hbad
    linarith
  have hrise : D 1 p a<D 1 p d := by
    rw [hed]
    apply (lt_div_iff₀ (sub_pos.mpr hxh')).mpr
    unfold tangent at hend' hbad
    linarith
  have hprop := first_nonincrease_propagates (m:=1) (show 1≤p by linarith)
    ha0 hc.1 (by linarith [hc.2,hd.1] : c≤d)
    (by linarith [hd.2,show half=(1:ℝ)/2 from rfl]) hdrop.le
  linarith

-- Choose a point immediately to the right while preserving two strict
-- inequalities, using actual continuity (not a numerical tolerance).
lemma phase_right_near {f k : ℝ→ℝ} {a b : ℝ} (hab : a<b)
    (hf : ContinuousAt f a) (hk : ContinuousAt k a) (hf0 : 0<f a) (hk0 : 0<k a) :
    ∃ c,a<c ∧ c<b ∧ 0<f c ∧ 0<k c := by
  have he : {x | 0<f x ∧ 0<k x}∈𝓝 a :=
    inter_mem (hf.preimage_mem_nhds (Ioi_mem_nhds hf0)) (hk.preimage_mem_nhds (Ioi_mem_nhds hk0))
  obtain ⟨e,he0,he⟩ := Metric.mem_nhds_iff.mp he
  let d := min e (b-a)/2
  have hd : 0<d := div_pos (lt_min he0 (sub_pos.mpr hab)) (by norm_num)
  have hde : d<e := by dsimp [d]; linarith [min_le_left e (b-a)]
  have hdb : a+d<b := by dsimp [d]; linarith [min_le_right e (b-a)]
  have hball : a+d∈Metric.ball a e := by
    rw [Metric.mem_ball,Real.dist_eq,show a+d-a=d by ring,abs_of_pos hd]
    exact hde
  exact ⟨a+d,by linarith,hdb,(he hball).1,(he hball).2⟩

-- Strict support margins exist for every fixed p≥3, including the
-- interval where the earlier p≥6 whole-domain tangent is false.
theorem phase_cutoff_exists {p : ℝ} (hp : 3≤p) :
    ∃ v h : ℝ, sigmaSix p/3<v ∧ v<quarter ∧ quarter<h ∧ h<half ∧
      tangent p v h<F 1 p h ∧ 3*F 1 p v<F 1 p h := by
  let u := sigmaSix p/3
  let h0 := 1-sigmaSix p
  obtain ⟨hs,hs'⟩ := phase_sigma_bounds hp
  have hu0 : 0<u := by dsimp [u]; linarith [show half=(1:ℝ)/2 from rfl]
  have huq : u<quarter := by dsimp [u,quarter]; linarith
  have h0q : quarter<h0 := by dsimp [h0,quarter]; linarith
  have h0h : h0<half := by dsimp [h0,half] at *; linarith
  have hgap := phase_cross_tangent_gap hp
  have hf (x : ℝ) : ContinuousAt (F 1 p) x := (first_deriv (m:=1) (show 1≤p by linarith) x).continuousAt
  have hg : ContinuousAt (fun x=>F 1 p x-tangent p u x) h0 :=
    (hf h0).sub (by unfold tangent; fun_prop)
  obtain ⟨h,hh0,hhh,hgh,_⟩ := phase_right_near h0h hg
    (show ContinuousAt (fun _ : ℝ=>(1:ℝ)) h0 from continuousAt_const) (by dsimp [h0,u] at *; linarith) (by norm_num)
  have hsym : F 1 p h0=3*F 1 p u := by
    dsimp [h0,u]
    unfold F
    rw [show g 1 (1-sigmaSix p)=g 1 (sigmaSix p) by unfold g; ring]
    exact phase_sigma_balance hp
  have hstrict : F 1 p h0<F 1 p h := low_strict (m:=1) (by linarith)
    (by linarith [show quarter=(1:ℝ)/4 from rfl]) hh0
    (by linarith [show half=(1:ℝ)/2 from rfl])
  have hD : ContinuousAt (D 1 p) u := (second_deriv (m:=1) (p:=p) hu0
    (by linarith [show quarter=(1:ℝ)/4 from rfl])).continuousAt
  have hv1 : ContinuousAt (fun x=>F 1 p h-tangent p x h) u := by
    unfold tangent
    exact continuousAt_const.sub ((hf u).add ((continuousAt_const.sub continuousAt_id).mul hD))
  have hv2 : ContinuousAt (fun x=>F 1 p h-3*F 1 p x) u :=
    continuousAt_const.sub (continuousAt_const.mul (hf u))
  obtain ⟨v,hvu,hvq,hv1',hv2'⟩ := phase_right_near huq hv1 hv2
    (by linarith) (by linarith)
  exact ⟨v,h,hvu,hvq,h0q.trans hh0,hhh,by linarith,by linarith⟩

#print axioms phase_cross_tangent_gap
#print axioms phase_cutoff_exists
#print axioms phase_tangent_support
end
end SparsePartition.RealPower
