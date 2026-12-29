import ProfileRealPower

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- Strict curvature monotonicity on the low half. -/
lemma Q_strict_anti {m p x y : ℝ} (hp : 1 ≤ p)
    (hxy : x < y) (hy : 2*y ≤ m) : Q m p y < Q m p x := by
  have h := mul_lt_mul_of_pos_left (g_strict_mono hxy hy)
    (show 0 < 4*p-2 by linarith)
  unfold Q
  linarith only [h]

/-- Once the derivative fails to increase it decreases strictly thereafter,
    provided the second comparison interval is nonempty. -/
theorem first_strict_drop_propagates {m p u v w : ℝ} (hp : 1 ≤ p)
    (hu : 0 < u) (huv : u < v) (hvw : v < w) (hw : 2*w < m)
    (hdrop : D m p v ≤ D m p u) : D m p w < D m p v := by
  have slope (a b : ℝ) (ha : 0<a) (hab : a<b) (hb : 2*b<m) :
      ∃ c ∈ Ioo a b, DD m p c = (D m p b-D m p a)/(b-a) := by
    have hc : ContinuousOn (D m p) (Icc a b) := by
      intro x hx
      exact (second_deriv (m:=m) (p:=p) (by linarith [hx.1])
        (by linarith [hx.2])).continuousAt.continuousWithinAt
    exact exists_hasDerivAt_eq_slope (D m p) (DD m p) hab hc
      (fun x hx => second_deriv (m:=m) (p:=p)
        (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨c,hc,hec⟩ := slope u v hu huv (by linarith)
  have hcDD : DD m p c ≤ 0 := by
    rw [hec]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdrop) (by linarith)
  have hcQ := dd_nonpos_imp hp (by linarith [hc.1]) (by linarith [hc.2]) hcDD
  obtain ⟨s,hs,hes⟩ := slope v w (by linarith) hvw hw
  have hsQ : Q m p s < 0 :=
    (Q_strict_anti hp (show c<s by linarith [hc.2,hs.1])
      (show 2*s≤m by linarith [hs.2])).trans_le hcQ
  have hsDD : DD m p s < 0 :=
    mul_neg_of_pos_of_neg (DD_factor_pos hp (by linarith [hs.1])
      (by linarith [hs.2])) hsQ
  rw [hes] at hsDD
  have h := (div_lt_iff₀ (sub_pos.mpr hvw)).mp hsDD
  linarith

theorem delta_strict_drop_propagates {m p : ℝ} (hp : 1 ≤ p)
    {i j l : ℕ} (hij : i<j) (hjl : j<l)
    (hl : 2*((l:ℝ)+1)≤m)
    (h : delta m p j≤delta m p i) : delta m p l<delta m p j := by
  obtain ⟨u,hu,heu⟩ := slope_witness (m:=m) hp i
  obtain ⟨v,hv,hev⟩ := slope_witness (m:=m) hp j
  obtain ⟨w,hw,hew⟩ := slope_witness (m:=m) hp l
  have hij' : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show i+1≤j by omega)
  have hjl' : (j:ℝ)+1≤(l:ℝ) := by exact_mod_cast (show j+1≤l by omega)
  have h0 : 0≤(i:ℝ) := by positivity
  rw [←heu,←hev] at h
  rw [←hew,←hev]
  exact first_strict_drop_propagates hp (by linarith [hu.1])
    (by linarith [hu.2,hv.1]) (by linarith [hv.2,hw.1]) (by linarith [hw.2]) h

/-- Non-strict objective inequalities already exclude these two exchanges. -/
theorem ordinary_forbid_three_low {m x y z : ℕ} {p : ℝ}
    (hp : 1≤p) (hm : 0<m) (hxy : x+2≤y) (hyz : y≤z) (hz : 2*z≤m)
    (hin : F m p x+F m p y≤F m p ((x:ℝ)+1)+F m p (y-1:ℕ))
    (hout : F m p y+F m p z≤F m p (y-1:ℕ)+F m p ((z:ℝ)+1)) :
    False := by
  have hyc : ((y-1:ℕ):ℝ)+1=y := by exact_mod_cast (show y-1+1=y by omega)
  have hd : delta m p (y-1)≤delta m p x := by
    unfold delta; rw [hyc]; linarith
  have he : delta m p (y-1)≤delta m p z := by
    unfold delta; rw [hyc]; linarith
  by_cases hnext : 2*(z+1)≤m
  · have hle : 2*((z:ℝ)+1)≤m := by exact_mod_cast hnext
    exact (not_lt_of_ge he) (delta_strict_drop_propagates hp
      (show x<y-1 by omega) (show y-1<z by omega) hle hd)
  · have hcenter := center_nonincrease p hp hz (by omega) (by omega : z+1≤m)
    have hylo : 2*(y:ℝ)≤m := by exact_mod_cast (show 2*y≤m by omega)
    have hy0 : 0≤((y-1:ℕ):ℝ) := by positivity
    have hy1 : ((y-1:ℕ):ℝ)<(y:ℝ) := by linarith
    have hpos : 0<delta m p (y-1) := by
      unfold delta; rw [hyc]
      exact sub_pos.mpr (low_strict hp hy0 hy1 hylo)
    linarith

#print axioms Q_strict_anti
#print axioms first_strict_drop_propagates
#print axioms delta_strict_drop_propagates
#print axioms ordinary_forbid_three_low
end
end SparsePartition.RealPower
