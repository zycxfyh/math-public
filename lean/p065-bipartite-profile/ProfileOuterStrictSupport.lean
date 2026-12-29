import ProfileGeneralKGrid

namespace SparsePartition.RealPower
noncomputable section
open Set

-- New strictness only. The existing weak tangent support is consumed below.
lemma outer_DD_quarter_pos {p x : ℝ} (hp : 3≤p) (hx : 0<x) (hxq : x≤quarter) :
    0<DD 1 p x := by
  have hq := Q_anti (m:=1) (show 1≤p by linarith) hxq (by norm_num [quarter])
  have hv : Q 1 p quarter=p/4-5/8 := by rw [Q,g_quarter]; ring
  rw [hv] at hq
  exact mul_pos (DD_factor_pos (m:=1) (show 1≤p by linarith) hx
    (by linarith [show quarter=(1:ℝ)/4 from rfl])) (by linarith)

lemma outer_D_strict_quarter {p a b : ℝ} (hp : 3≤p) (ha : 0≤a) (hab : a<b)
    (hb : b≤quarter) : D 1 p a<D 1 p b := by
  rcases eq_or_lt_of_le ha with rfl|ha
  · have hz : D 1 p 0=0 := by simp [D,g,Real.zero_rpow (show p-1≠0 by linarith)]
    rw [hz]
    have hB : 2*b<1 := by linarith [show quarter=(1:ℝ)/4 from rfl]
    have hb0 : 0<b := hab
    unfold D
    exact mul_pos (mul_pos (by linarith) (by linarith))
      (Real.rpow_pos_of_pos (g_positive hb0 hB) _)
  · have hc : ContinuousOn (D 1 p) (Icc a b) := by
      intro x hx
      exact (second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl])).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (D 1 p) (DD 1 p) hab hc
      (fun x hx=>second_deriv (m:=1) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2,show quarter=(1:ℝ)/4 from rfl]))
    have hh := outer_DD_quarter_pos hp (by linarith [hc'.1]) (hc'.2.le.trans hb)
    rw [he] at hh
    have hD := (lt_div_iff₀ (sub_pos.mpr hab)).mp hh
    linarith only [hD]

lemma outer_tangent_left_strict {p a x : ℝ} (hp : 3≤p) (hx : 0≤x) (hxa : x<a)
    (ha : a≤quarter) : tangent p a x<F 1 p x := by
  obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) hxa
  have hD := outer_D_strict_quarter hp (hx.trans hc.1.le) hc.2 ha
  rw [he] at hD
  have hS := (div_lt_iff₀ (sub_pos.mpr hxa)).mp hD
  unfold tangent
  nlinarith only [hS]

/-- Adjacent secant equality is strict away from its two consecutive
grid contacts. The weak supporting tangents are already verified. -/
theorem outer_secant_support_strict {p a b v h : ℝ} (hp : 3≤p)
    (ha : 0≤a) (hab : a<b) (hbv : b≤v) (hv : v≤quarter) (hvh : v≤h)
    (hh : h≤half) (hend : tangent p v h≤F 1 p h) :
    ∃ L : ℝ, F 1 p a+(b-a)*L=F 1 p b ∧
      ∀ x : ℝ, 0≤x→x≤h→(x≤a ∨ b≤x) →
        F 1 p a+(x-a)*L≤F 1 p x ∧
          ((x<a ∨ b<x)→F 1 p a+(x-a)*L<F 1 p x) := by
  obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) hab
  let L := D 1 p c
  have hb0 : 0≤b := ha.trans hab.le
  have hav : a≤v := hab.le.trans hbv
  have hbq : b≤quarter := hbv.trans hv
  have hLow : D 1 p a<L := outer_D_strict_quarter hp ha hc.1 (hc.2.le.trans hbq)
  have hHigh : L<D 1 p b := outer_D_strict_quarter hp (ha.trans hc.1.le) hc.2 hbq
  have hEq : F 1 p a+(b-a)*L=F 1 p b := by
    dsimp [L]
    rw [he]
    field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  refine ⟨L,hEq,?_⟩
  intro x hx hxh hside
  rcases hside with hxa|hbx
  · have hS := phase_tangent_support hp ha hav hv hvh hh hend hx hxh
    have hw := mul_le_mul_of_nonpos_left hLow.le (sub_nonpos.mpr hxa)
    have hline : F 1 p a+(x-a)*L≤tangent p a x := by unfold tangent; linarith only [hw]
    refine ⟨hline.trans hS,?_⟩
    intro hstrict
    have hxa' : x<a := hstrict.resolve_right (by linarith)
    have hs := mul_lt_mul_of_neg_left hLow (sub_neg.mpr hxa')
    have H : F 1 p a+(x-a)*L<tangent p a x := by unfold tangent; linarith only [hs]
    exact H.trans_le hS
  · have hS := phase_tangent_support hp hb0 hbv hv hvh hh hend hx hxh
    have hline : F 1 p a+(x-a)*L=F 1 p b+(x-b)*L := by rw [←hEq]; ring
    have hw := mul_le_mul_of_nonneg_left hHigh.le (sub_nonneg.mpr hbx)
    have H : F 1 p b+(x-b)*L≤tangent p b x := by unfold tangent; linarith only [hw]
    refine ⟨by rw [hline]; exact H.trans hS,?_⟩
    intro hstrict
    have hbx' : b<x := hstrict.resolve_left (by linarith)
    have hs := mul_lt_mul_of_pos_left hHigh (sub_pos.mpr hbx')
    have H' : F 1 p b+(x-b)*L<tangent p b x := by unfold tangent; linarith only [hs]
    rw [hline]
    exact H'.trans_le hS

#print axioms outer_DD_quarter_pos
#print axioms outer_D_strict_quarter
#print axioms outer_tangent_left_strict
#print axioms outer_secant_support_strict
end
end SparsePartition.RealPower
