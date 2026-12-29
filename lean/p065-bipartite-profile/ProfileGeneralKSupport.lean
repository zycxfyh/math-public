import ProfileGeneralKEndpointGap

namespace SparsePartition.RealPower
noncomputable section
open Set Filter
open scoped Topology

/-- General k root geometry, before any finite or graph extremization. -/
lemma generalK_root_geometry {k p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    let c := k^(1/3:ℝ)
    let α := generalRoot k p
    c^3=k ∧ (3/2:ℝ)≤c ∧ 2<c^2 ∧ α≤c ∧ α<k/2 := by
  let c := k^(1/3:ℝ)
  let α := generalRoot k p
  have hk0 : 0<k := by linarith
  have hc0 : 0<c := Real.rpow_pos_of_pos hk0 _
  have hc3 : c^3=k := third_root_cube hk0.le
  obtain ⟨ha,hac,_⟩ := generalRoot_bounds (show 1<k by linarith) hp
  have hc : (3/2:ℝ)≤c := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(3/2:ℝ)) hc0.le
      (by norm_num : (0:ℝ)<3)).mp
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast,hc3]
    norm_num <;> linarith
  have hc2 : 2<c^2 := by
    have h := mul_nonneg (show 0≤c-3/2 by linarith) (show 0≤c+3/2 by linarith)
    nlinarith only [h]
  have hcK : c<k/2 := by
    have h := mul_pos hc0 (show 0<c^2-2 by linarith)
    nlinarith only [h,hc3]
  exact ⟨hc3,hc,hc2,hac,hac.trans_lt hcK⟩

lemma generalK_crossing_geometry {k p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    let u := generalUnit k p
    0<u ∧ u<1/(k+1) ∧ half<k*u ∧ 1/(k+1)<1-k*u ∧
      F 1 p (1-k*u)=k*F 1 p u := by
  let u := generalUnit k p
  let α := generalRoot k p
  have hk0 : 0<k := by linarith
  have hp0 : 0<p := by linarith
  obtain ⟨ha,_,haK⟩ := generalRoot_bounds (show 1<k by linarith) hp
  obtain ⟨_,_,_,_,haHalf⟩ := generalK_root_geometry hk hp
  have hα0 : 0<α := by linarith
  have hD : 0<k^2-α := by nlinarith only [haK,mul_nonneg hk0.le (show 0≤k-1 by linarith)]
  have hu0 : 0<u := div_pos (sub_pos.mpr haK) hD
  have huCap : u<1/(k+1) := by
    change (k-α)/(k^2-α)<1/(k+1)
    apply (div_lt_div_iff₀ hD (show 0<k+1 by linarith)).mpr
    nlinarith only [mul_pos hk0 (show 0<α-1 by linarith)]
  have hmult := mul_lt_mul_of_pos_left haHalf (show 0<2*k-1 by linarith)
  have hsig : half<k*u := by
    rw [show k*u=k*(k-α)/(k^2-α) by dsimp [u,generalUnit]; ring]
    apply (lt_div_iff₀ hD).mpr
    unfold half
    nlinarith only [hmult,hk0]
  have hcap := mul_lt_mul_of_pos_left huCap hk0
  have hrecip : 1/(k+1)+k*(1/(k+1))=1 := by field_simp [show k+1≠0 by linarith] <;> ring
  have h0cap : 1/(k+1)<1-k*u := by linarith only [hcap,hrecip]
  have hu1 : u<1 := by
    have h : (1:ℝ)/(k+1)<1 := (div_lt_iff₀ (show 0<k+1 by linarith)).mpr (by linarith)
    exact huCap.trans h
  have hg : g 1 (1-k*u)=α*g 1 u := by
    unfold g u generalUnit
    change (1-k*((k-α)/(k^2-α)))*(1-(1-k*((k-α)/(k^2-α))))=
      α*(((k-α)/(k^2-α))*(1-((k-α)/(k^2-α))))
    field_simp [hD.ne'] <;> ring
  have hpow : α^p=k := generalK_positive_root_pow hk0.le hp0
  have hcost : F 1 p (1-k*u)=k*F 1 p u := by
    unfold F
    rw [hg,Real.mul_rpow hα0.le (g_nonneg_norm hu0.le hu1.le),hpow]
  exact ⟨hu0,huCap,hsig,h0cap,hcost⟩

/-- The crossing tangent gap for every real k≥4: reduce to one exact
Bernoulli inequality and the cubic-root factorization. -/
lemma generalK_cross_tangent_gap {k p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    tangent p (generalUnit k p) (1-k*generalUnit k p) <
      F 1 p (1-k*generalUnit k p) := by
  let u := generalUnit k p
  let h := 1-k*u
  let α := generalRoot k p
  let c := k^(1/3:ℝ)
  let A := k^2-2*k+α
  let B := k^2-2*k+c
  have hk0 : 0<k := by linarith
  have hp0 : 0<p := by linarith
  obtain ⟨ha,_,haK⟩ := generalRoot_bounds (show 1<k by linarith) hp
  obtain ⟨hc3,hc,hc2,hac,_⟩ := generalK_root_geometry hk hp
  obtain ⟨hu0,huCap,_,_,hcost⟩ := generalK_crossing_geometry hk hp
  have hD : 0<k^2-α := by nlinarith only [haK,mul_nonneg hk0.le (show 0≤k-1 by linarith)]
  have hBernPow : α^(p/3:ℝ)=c := by
    unfold α generalRoot c
    rw [←Real.rpow_mul hk0.le,show (1/p)*(p/3)=1/3 by field_simp [hp0.ne'] <;> ring]
  have hBerno := one_add_mul_self_le_rpow_one_add (s:=α-1) (p:=p/3)
    (by linarith : -1≤α-1) (by linarith : 1≤p/3)
  rw [show 1+(α-1)=α by ring,hBernPow] at hBerno
  have hBern : p*(α-1)≤3*(c-1) := by nlinarith only [hBerno]
  have hc1 : 0<c-1 := by linarith
  have hA0 : 0≤A := by dsimp [A]; nlinarith only [ha,mul_nonneg hk0.le (show 0≤k-2 by linarith)]
  have hAB : A≤B := by dsimp [A,B]; linarith
  have hL := mul_le_mul hBern hAB hA0 (by linarith : 0≤3*(c-1))
  have hk9 : 9≤(k-1)^2 := by
    have h := mul_nonneg (show 0≤k-4 by linarith) (show 0≤k+2 by linarith)
    nlinarith only [h]
  have hM := mul_le_mul_of_nonneg_left (show c-1≤c*(c+1)-3 by nlinarith only [hc2]) (sq_nonneg (k-1))
  have hN := mul_lt_mul_of_pos_right (show (3:ℝ)<(k-1)^2 by linarith) hc1
  have hbase : 3*B<(k-1)^2*(c*(c+1)) := by
    dsimp [B]
    nlinarith only [hM,hN]
  have hfactor : (c-1)*((k-1)^2*(c*(c+1)))=(k-1)^2*(k-c) := by
    rw [←hc3]; ring
  have hStr := mul_lt_mul_of_pos_left hbase hc1
  rw [hfactor] at hStr
  have hR := mul_le_mul_of_nonneg_left (show k-c≤k-α by linarith) (sq_nonneg (k-1))
  have hI : p*(α-1)*A<(k-1)^2*(k-α) := by
    exact hL.trans_lt ((show 3*(c-1)*B<(k-1)^2*(k-c) by nlinarith only [hStr]).trans_le hR)
  have hLId : p*(1-2*u)*(h-u)=k*(p*(α-1)*A)/(k^2-α)^2 := by
    unfold h u generalUnit A
    change p*(1-2*((k-α)/(k^2-α)))*(1-k*((k-α)/(k^2-α))-((k-α)/(k^2-α)))=_
    field_simp [hD.ne'] <;> ring
  have hRId : (k-1)*g 1 u=k*((k-1)^2*(k-α))/(k^2-α)^2 := by
    unfold g u generalUnit
    change (k-1)*(((k-α)/(k^2-α))*(1-((k-α)/(k^2-α))))=_
    field_simp [hD.ne'] <;> ring
  have hgap : p*(1-2*u)*(h-u)<(k-1)*g 1 u := by
    rw [hLId,hRId]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hI hk0) (pow_pos hD _)
  have hu1 : u<1 := by
    exact huCap.trans ((div_lt_iff₀ (show 0<k+1 by linarith)).mpr (by linarith))
  have hg : 0<g 1 u := mul_pos hu0 (sub_pos.mpr hu1)
  have hP : (g 1 u)^(p-1)*g 1 u=(g 1 u)^p := by
    rw [Real.rpow_sub_one hg.ne']
    field_simp [hg.ne'] <;> ring
  have hPmul := congrArg (fun z : ℝ => (k-1)*z) hP
  have hmul := mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hg (p-1))
  change tangent p u h<F 1 p h
  rw [show F 1 p h=k*F 1 p u from hcost]
  unfold tangent D F
  nlinarith only [hmul,hPmul]

/-- Adaptive cutoff for all k≥4, including cases h0<1/4.
Reuses the established right-neighborhood and differentiability facts. -/
theorem generalK_cutoff_exists {k p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ v h : ℝ, generalUnit k p<v ∧ v<1/(k+1) ∧ 1/(k+1)<h ∧ h<half ∧
      tangent p v h<F 1 p h ∧ k*F 1 p v<F 1 p h := by
  let u := generalUnit k p
  let h0 := 1-k*u
  obtain ⟨hu0,huCap,hsig,h0cap,hcost⟩ := generalK_crossing_geometry hk hp
  have h0h : h0<half := by unfold h0; unfold half at *; linarith
  have h0pos : 0<h0 := (one_div_pos.mpr (show 0<k+1 by linarith)).trans h0cap
  have hquarter : 1/(k+1)<quarter := by
    apply (div_lt_iff₀ (show 0<k+1 by linarith)).mpr
    unfold quarter; linarith
  have hg := generalK_cross_tangent_gap hk hp
  have hf (x : ℝ) : ContinuousAt (F 1 p) x :=
    (first_deriv (m:=1) (show 1≤p by linarith) x).continuousAt
  have hgCont : ContinuousAt (fun x=>F 1 p x-tangent p u x) h0 :=
    (hf h0).sub (by unfold tangent; fun_prop)
  obtain ⟨h,hh0,hh,hght,_⟩ := phase_right_near h0h hgCont
    (show ContinuousAt (fun _ : ℝ=>(1:ℝ)) h0 from continuousAt_const) (by dsimp [u,h0] at *; linarith) (by norm_num)
  have hstrict : F 1 p h0<F 1 p h := low_strict (m:=1) (show 1≤p by linarith) h0pos.le hh0
    (by unfold half at hh; linarith)
  have hD : ContinuousAt (D 1 p) u := (second_deriv (m:=1) (p:=p) hu0
    (by have h := huCap.trans hquarter; unfold quarter at h; linarith)).continuousAt
  have hv1 : ContinuousAt (fun x=>F 1 p h-tangent p x h) u := by
    unfold tangent
    exact continuousAt_const.sub ((hf u).add ((continuousAt_const.sub continuousAt_id).mul hD))
  have hv2 : ContinuousAt (fun x=>F 1 p h-k*F 1 p x) u :=
    continuousAt_const.sub (continuousAt_const.mul (hf u))
  obtain ⟨v,hvu,hvq,hv1',hv2'⟩ := phase_right_near huCap hv1 hv2
    (by linarith) (by linarith)
  exact ⟨v,h,hvu,hvq,h0cap.trans hh0,hh,by linarith,by linarith⟩

#print axioms generalK_root_geometry
#print axioms generalK_crossing_geometry
#print axioms generalK_cross_tangent_gap
#print axioms generalK_cutoff_exists

end
end SparsePartition.RealPower
