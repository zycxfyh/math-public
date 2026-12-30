/- P045 exact conditional scalar factors. UNCOMPILED candidate.
   Reuses accepted rational-factor, ordinary-pair and finite-minorant interfaces.
   No geometry, packing or tiling realization theorem is asserted. -/
import P045FiniteFactor
namespace P045
open Finset
open scoped BigOperators

noncomputable def exactRoot : ℝ := Real.sqrt (4/3)
noncomputable def exactA : ℝ := (exactRoot+1)/(2*Real.sqrt (7/6))
noncomputable def exactB : ℝ := (exactRoot+2)/(3*Real.sqrt (10/9))

theorem exactRoot_sq : exactRoot^2=4/3 := Real.sq_sqrt (by norm_num)
theorem exactRoot_ge : 1≤exactRoot := by
  apply sqrt_le_of_sq_le (by norm_num) (Real.sqrt_nonneg _)
  change (1:ℝ)^2 ≤ exactRoot^2
  rw [exactRoot_sq]
  norm_num

theorem exactA_eq : exactA^2*(2*(exactRoot^2+1))=(exactRoot+1)^2 := by
  have hd : (2*Real.sqrt (7/6))^2=2*(exactRoot^2+1) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),exactRoot_sq]
    norm_num
  have hz : (2*Real.sqrt (7/6))^2≠0 := by positivity
  unfold exactA
  rw [div_pow,←hd,div_mul_cancel₀ _ hz]

theorem exactB_eq : exactB^2*(3*(exactRoot^2+2))=(exactRoot+2)^2 := by
  have hd : (3*Real.sqrt (10/9))^2=3*(exactRoot^2+2) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),exactRoot_sq]
    norm_num
  have hz : (3*Real.sqrt (10/9))^2≠0 := by positivity
  unfold exactB
  rw [div_pow,←hd,div_mul_cancel₀ _ hz]

theorem exactA_bounds : 0≤exactA ∧ exactA≤1 := by
  have h0 : 0≤exactA := by
    unfold exactA exactRoot
    positivity
  refine ⟨h0,sqrt_le_of_sq_le h0 (by norm_num) ?_⟩
  apply (mul_le_mul_iff_of_pos_right (show 0<2*(exactRoot^2+1) by positivity)).mp
  rw [exactA_eq]
  nlinarith only [sq_nonneg (exactRoot-1)]

theorem exactB_bounds : 0≤exactB ∧ exactB≤1 := by
  have h0 : 0≤exactB := by
    unfold exactB exactRoot
    positivity
  refine ⟨h0,sqrt_le_of_sq_le h0 (by norm_num) ?_⟩
  apply (mul_le_mul_iff_of_pos_right (show 0<3*(exactRoot^2+2) by positivity)).mp
  rw [exactB_eq]
  nlinarith only [sq_nonneg (exactRoot-1)]

/-- Exact rational separating certificate between the third-weight extremum
    and the stronger half-weight cap. -/
theorem exactB_lt_998 : exactB < 998/1000 := by
  let R : ℝ := 1154700/1000000
  let Q : ℝ := 998/1000
  have hR1 : 1≤R := by norm_num [R]
  have hRS : R≤exactRoot := by
    apply sqrt_le_of_sq_le (by linarith) (by linarith [exactRoot_ge])
    rw [exactRoot_sq]
    norm_num [R]
  have hmono := third_ratio_mono R exactRoot hR1 hRS
  have hnum : (R+2)^2<Q^2*(3*(R^2+2)) := by norm_num [R,Q]
  have hd : 0<exactRoot^2+2 := by positivity
  have he : 0<3*(R^2+2) := by positivity
  have hsq : exactB^2<Q^2 := by
    apply (mul_lt_mul_iff_left₀ he).mp
    apply (mul_lt_mul_iff_left₀ hd).mp
    calc
      (exactB^2*(3*(R^2+2)))*(exactRoot^2+2)
          = (exactB^2*(3*(exactRoot^2+2)))*(R^2+2) := by ring
      _ = (exactRoot+2)^2*(R^2+2) := by rw [exactB_eq]
      _ ≤ (R+2)^2*(exactRoot^2+2) := hmono
      _ < (Q^2*(3*(R^2+2)))*(exactRoot^2+2) := mul_lt_mul_of_pos_right hnum hd
  change exactB<Q
  by_contra! hh
  have hz := mul_nonneg (show 0≤exactB-Q by linarith)
    (show 0≤exactB+Q by linarith [exactB_bounds.1,show 0≤Q by norm_num [Q]])
  nlinarith only [hsq,hz]

/-- The root cap follows from the exact rational radicand, no approximation. -/
theorem exact_root_majorizes (s : ℝ) (hs : 1≤s) (hcap : s^2≤4/3) :
    s≤exactRoot := by
  apply sqrt_le_of_sq_le (by linarith) (by linarith [exactRoot_ge])
  rw [exactRoot_sq]
  exact hcap

theorem exactA_mixed (s t : ℝ) (hs : 1≤s) (hs2 : s^2≤4/3)
    (ht : t=1/3 ∨ 1/2≤t) (ht' : t≤1) :
    exactA^2*(t*s^2+1-t)≤(t*s+1-t)^2 := by
  have h : halfBound exactA s :=
    halfBound_down exactA s exactRoot hs (exact_root_majorizes s hs hs2)
      (by unfold halfBound; exact exactA_eq.le)
  rcases ht with rfl|ht
  · exact weighted_third_bound exactA s (half_to_third _ _ h (by linarith))
  · exact weighted_half_bound exactA s t hs ht ht' h

theorem exactB_mixed (s t : ℝ) (hs : 1≤s) (hs2 : s^2≤4/3)
    (ht : t=1/3 ∨ 1/2≤t) (ht' : t≤1)
    (hcap : 1/2≤t → s^2≤5/4) :
    exactB^2*(t*s^2+1-t)≤(t*s+1-t)^2 := by
  rcases ht with rfl|ht
  · exact weighted_third_bound exactB s
      (thirdBound_down _ _ _ hs (exact_root_majorizes s hs hs2)
        (by unfold thirdBound; exact exactB_eq.le))
  · let Q : ℝ := 998/1000
    let U : ℝ := 1118034/1000000
    have hU : s≤U := by
      apply sqrt_le_of_sq_le (by linarith) (by norm_num [U])
      exact (hcap ht).trans (by norm_num [U])
    have hb : halfBound Q s :=
      halfBound_down Q s U hs hU (by norm_num [halfBound,Q,U])
    have hq : exactB≤Q := exactB_lt_998.le
    have hq2 : exactB^2≤Q^2 := by
      have hh := mul_nonneg (show 0≤Q-exactB by linarith)
        (show 0≤Q+exactB by linarith [exactB_bounds.1,show 0≤Q by norm_num [Q]])
      nlinarith only [hh]
    have hh : halfBound exactB s := by
      unfold halfBound at hb ⊢
      exact (mul_le_mul_of_nonneg_right hq2 (by positivity)).trans hb
    exact weighted_half_bound exactB s t hs ht ht' hh

/-- Generic dispatch from the existing low-side scalar pair theorems. -/
theorem exact_factor_pairs (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (q : ℝ) (hq : 0≤q ∧ q≤1)
    (hlocal : ∀ (s t : ℝ),1≤s → s^2≤4/3 → (t=1/3 ∨ 1/2≤t) → t≤1 →
      (A 6≤9/8*w → 1/2≤t → s^2≤5/4) →
      q^2*(t*s^2+1-t)≤(t*s+1-t)^2)
    (i j : ℕ) (hi : 3 ≤ i) (hi' : i < 6) (hj : 6 < j) :
    ((j:ℝ)-6)*Real.sqrt (A i)+(6-(i:ℝ))*Real.sqrt (A j)≥
      (((j:ℝ)-6)+(6-(i:ℝ)))*(q*Real.sqrt (A 6)) := by
  by_cases he:i=3
  · subst i
    have hn := triangle_pair_bound w A h j hj
    have hj' : (j:ℝ)>6 := by exact_mod_cast hj
    have hscale : q*Real.sqrt (A 6)≤Real.sqrt (A 6) := by
      simpa using mul_le_mul_of_nonneg_right hq.2 (Real.sqrt_nonneg (A 6))
    have hm := mul_le_mul_of_nonneg_left hscale (show 0≤(j:ℝ)-6+3 by linarith)
    norm_num at hn hm ⊢
    linarith only [hn,hm]
  · have hp := ordinary_pair_bound w A h q hq.1 hlocal i j (by omega) hi' hj
    nlinarith only [hp]

theorem finite_exactA {I : Type*} [Fintype I]
    (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (k : I→ℕ) (hk : ∀ i,3≤k i) (P : I→ℝ)
    (hP : ∀ i,2*Real.sqrt (A (k i))≤P i) (E : ℝ) (hE : 0≤E)
    (hsides : (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E) :
    2*exactA*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*exactA*Real.sqrt (A 6)*E
      ≤ ∑ i : I,P i :=
  finite_scalar_pair_bound w A h exactA exactA_bounds
    (exact_factor_pairs w A h exactA exactA_bounds
      (fun s t hs hss ht ht' _ => exactA_mixed s t hs hss ht ht'))
    k hk P hP E hE hsides

theorem finite_exactB {I : Type*} [Fintype I]
    (w : ℝ) (A : ℕ→ℝ) (h : Areas w A) (hcap : A 6≤9/8*w)
    (k : I→ℕ) (hk : ∀ i,3≤k i) (P : I→ℝ)
    (hP : ∀ i,2*Real.sqrt (A (k i))≤P i) (E : ℝ) (hE : 0≤E)
    (hsides : (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E) :
    2*exactB*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*exactB*Real.sqrt (A 6)*E
      ≤ ∑ i : I,P i :=
  finite_scalar_pair_bound w A h exactB exactB_bounds
    (exact_factor_pairs w A h exactB exactB_bounds
      (fun s t hs hss ht ht' hc => exactB_mixed s t hs hss ht ht' (hc hcap)))
    k hk P hP E hE hsides

#print axioms exactA_eq
#print axioms exactB_eq
#print axioms exactB_lt_998
#print axioms exactA_mixed
#print axioms exactB_mixed
#print axioms finite_exactA
#print axioms finite_exactB
end P045
