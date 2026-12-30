/- P045 scalar refinement of Wang's Theorem 8.1.
   Two-point integer-side interpolation, no analytic optimization or geometry
   imported as a new theorem. Exact rational constants. -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
namespace P045

def halfBound (q S : ℝ) : Prop := q^2*(2*(S^2+1))≤(S+1)^2
def thirdBound (q S : ℝ) : Prop := q^2*(3*(S^2+2))≤(S+2)^2

theorem half_ratio_mono (s S : ℝ) (hs : 1≤s) (hS : s≤S) :
    (S+1)^2*(s^2+1)≤(s+1)^2*(S^2+1) := by
  have hprod : 1≤s*S := by
    nlinarith [mul_nonneg (show 0≤s-1 by linarith) (show 0≤S-1 by linarith)]
  apply sub_nonneg.mp
  calc
    (s+1)^2*(S^2+1)-(S+1)^2*(s^2+1)=2*(S-s)*(s*S-1) := by ring
    _ ≥ 0 := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hS)) (sub_nonneg.mpr hprod)

theorem third_ratio_mono (s S : ℝ) (hs : 1≤s) (hS : s≤S) :
    (S+2)^2*(s^2+2)≤(s+2)^2*(S^2+2) := by
  have hprod : 1≤s*S := by
    nlinarith [mul_nonneg (show 0≤s-1 by linarith) (show 0≤S-1 by linarith)]
  have hnonneg : 0≤2*s*S+S+s-4 := by linarith
  apply sub_nonneg.mp
  calc
    (s+2)^2*(S^2+2)-(S+2)^2*(s^2+2)=2*(S-s)*(2*s*S+S+s-4) := by ring
    _ ≥ 0 := mul_nonneg (by linarith) hnonneg

theorem halfBound_down (q s S : ℝ) (hs : 1≤s) (hS : s≤S)
    (h : halfBound q S) : halfBound q s := by
  unfold halfBound at h ⊢
  have hd : 0<S^2+1 := by positivity
  apply (mul_le_mul_iff_of_pos_right hd).mp
  calc
    (q^2*(2*(s^2+1)))*(S^2+1)
      = (q^2*(2*(S^2+1)))*(s^2+1) := by ring
    _ ≤ (S+1)^2*(s^2+1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (s+1)^2*(S^2+1) := half_ratio_mono s S hs hS

theorem thirdBound_down (q s S : ℝ) (hs : 1≤s) (hS : s≤S)
    (h : thirdBound q S) : thirdBound q s := by
  unfold thirdBound at h ⊢
  have hd : 0<S^2+2 := by positivity
  apply (mul_le_mul_iff_of_pos_right hd).mp
  calc
    (q^2*(3*(s^2+2)))*(S^2+2)
      = (q^2*(3*(S^2+2)))*(s^2+2) := by ring
    _ ≤ (S+2)^2*(s^2+2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (s+2)^2*(S^2+2) := third_ratio_mono s S hs hS

theorem half_to_third (q s : ℝ) (h : halfBound q s) (hs : s^2≤2) :
    thirdBound q s := by
  unfold halfBound at h
  unfold thirdBound
  have hcross : (s+1)^2*(3*(s^2+2))≤(s+2)^2*(2*(s^2+1)) := by
    apply sub_nonneg.mp
    calc
      (s+2)^2*(2*(s^2+1))-(s+1)^2*(3*(s^2+2))=(s-1)^2*(2-s^2) := by ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) (by linarith)
  apply (mul_le_mul_iff_of_pos_right (show 0<2*(s^2+1) by positivity)).mp
  calc
    (q^2*(3*(s^2+2)))*(2*(s^2+1))
      = (q^2*(2*(s^2+1)))*(3*(s^2+2)) := by ring
    _ ≤ (s+1)^2*(3*(s^2+2)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (s+2)^2*(2*(s^2+1)) := hcross

theorem weighted_half_bound (q s t : ℝ) (hs : 1≤s)
    (ht : 1/2≤t) (ht' : t≤1) (h : halfBound q s) :
    q^2*(t*s^2+1-t)≤(t*s+1-t)^2 := by
  unfold halfBound at h
  have hD : 0≤t*s^2+1-t := by
    nlinarith [mul_nonneg (show 0≤t by linarith) (sq_nonneg s)]
  have hs2 : 1≤s^2 := by nlinarith [sq_nonneg (s-1)]
  have hDlow : (s^2+1)/2≤t*s^2+1-t := by
    nlinarith [mul_nonneg (show 0≤t-1/2 by linarith) (show 0≤s^2-1 by linarith)]
  have hvar : t*(1-t)≤1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hvar' : 2*(s^2+1)*(t*(1-t))≤(s^2+1)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hvar (show 0≤2*(s^2+1) by positivity)]
  have hcross : (s+1)^2*(t*s^2+1-t)≤2*(s^2+1)*(t*s+1-t)^2 := by
    apply sub_nonneg.mp
    calc
      2*(s^2+1)*(t*s+1-t)^2-(s+1)^2*(t*s^2+1-t)
        = (s-1)^2*((t*s^2+1-t)-2*(s^2+1)*(t*(1-t))) := by ring
      _ ≥ 0 := mul_nonneg (sq_nonneg _) (by linarith)
  apply (mul_le_mul_iff_of_pos_right (show 0<2*(s^2+1) by positivity)).mp
  calc
    (q^2*(t*s^2+1-t))*(2*(s^2+1))=(q^2*(2*(s^2+1)))*(t*s^2+1-t) := by ring
    _ ≤ (s+1)^2*(t*s^2+1-t) := mul_le_mul_of_nonneg_right h hD
    _ ≤ (t*s+1-t)^2*(2*(s^2+1)) := by linarith only [hcross]

theorem weighted_third_bound (q s : ℝ) (h : thirdBound q s) :
    q^2*((1/3)*s^2+1-1/3)≤((1/3)*s+1-1/3)^2 := by
  unfold thirdBound at h
  nlinarith only [h]

noncomputable def factor0 : ℝ := 99743/100000
noncomputable def factor1 : ℝ := 1247/1250

theorem factor0_pos : 0≤factor0 ∧ factor0≤1 := by norm_num [factor0]
theorem factor1_pos : 0≤factor1 ∧ factor1≤1 := by norm_num [factor1]

theorem factor0_mixed (s t : ℝ) (hs : 1≤s) (hs2 : s^2≤4/3)
    (ht : t=1/3 ∨ 1/2≤t) (ht' : t≤1) :
    factor0^2*(t*s^2+1-t)≤(t*s+1-t)^2 := by
  have hS : s≤1154701/1000000 := by
    by_contra! hh
    have hp := mul_pos (show 0<s-1154701/1000000 by linarith)
      (show 0<s+1154701/1000000 by linarith)
    nlinarith only [hp,hs2]
  have h0 : halfBound factor0 (1154701/1000000) := by norm_num [halfBound,factor0]
  have h := halfBound_down factor0 s _ hs hS h0
  rcases ht with rfl|ht
  · exact weighted_third_bound factor0 s (half_to_third _ _ h (by linarith))
  · exact weighted_half_bound factor0 s t hs ht ht' h

theorem factor1_mixed (s t : ℝ) (hs : 1≤s) (hs2 : s^2≤4/3)
    (ht : t=1/3 ∨ 1/2≤t) (ht' : t≤1)
    (hcap : 1/2≤t → s^2≤5/4) :
    factor1^2*(t*s^2+1-t)≤(t*s+1-t)^2 := by
  rcases ht with rfl|ht
  · have hS : s≤1154701/1000000 := by
      by_contra! hh
      have hp := mul_pos (show 0<s-1154701/1000000 by linarith)
        (show 0<s+1154701/1000000 by linarith)
      nlinarith only [hp,hs2]
    have h0 : thirdBound factor1 (1154701/1000000) := by norm_num [thirdBound,factor1]
    exact weighted_third_bound factor1 s (thirdBound_down _ s _ hs hS h0)
  · have hS : s≤1118034/1000000 := by
      by_contra! hh
      have hp := mul_pos (show 0<s-1118034/1000000 by linarith)
        (show 0<s+1118034/1000000 by linarith)
      nlinarith only [hp,hcap ht]
    have h0 : halfBound factor1 (1118034/1000000) := by norm_num [halfBound,factor1]
    exact weighted_half_bound factor1 s t hs ht ht' (halfBound_down _ s _ hs hS h0)

/-- Exact strict comparison to the explicit original constant, not a
   comparison of rounded decimals. -/
noncomputable def wangRho : ℝ := 2*Real.sqrt (Real.sqrt (4/3))/(1+Real.sqrt (4/3))

theorem factor0_strictly_improves_wang : wangRho<factor0 := by
  let S := Real.sqrt (4/3)
  let R : ℝ := 1154700/1000000
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=4/3 := Real.sq_sqrt (by norm_num)
  have hR0 : 1≤R := by norm_num [R]
  have hRS : R≤S := by
    by_contra! hh
    have hp := mul_pos (show 0<R-S by linarith) (show 0<R+S by linarith)
    have hr2 : R^2<4/3 := by norm_num [R]
    have hp' : 0 < R^2-S^2 := by calc
      0 < (R-S)*(R+S) := hp
      _ = R^2-S^2 := by ring
    have hbad : S^2 < R^2 := sub_pos.mp hp'
    rw [hS2] at hbad
    exact (not_lt_of_ge hr2.le) hbad
  have hSR : 1≤S*R := by
    nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤R-1 by linarith)]
  have hc : S*(1+R)^2≤R*(1+S)^2 := by
    apply sub_nonneg.mp
    calc
      R*(1+S)^2-S*(1+R)^2=(S-R)*(S*R-1) := by ring
      _ ≥ 0 := mul_nonneg (sub_nonneg.mpr hRS) (sub_nonneg.mpr hSR)
  have hb : 4*R<factor0^2*(1+R)^2 := by norm_num [R,factor0]
  have hD : 0<(1+S)^2 := by positivity
  have hD' : 0<(1+R)^2 := by positivity
  have hstrict : 4*S<factor0^2*(1+S)^2 := by
    apply (mul_lt_mul_iff_left₀ hD').mp
    calc
      (4*S)*(1+R)^2≤(4*R)*(1+S)^2 := by linarith only [hc]
      _ < (factor0^2*(1+R)^2)*(1+S)^2 := mul_lt_mul_of_pos_right hb hD
      _ = (factor0^2*(1+S)^2)*(1+R)^2 := by ring
  have he : wangRho^2=4*S/(1+S)^2 := by
    unfold wangRho
    change (2*Real.sqrt S/(1+S))^2=_
    rw [div_pow,mul_pow,Real.sq_sqrt hS0]
    norm_num
  have hsq : wangRho^2<factor0^2 := by rw [he]; exact (div_lt_iff₀ hD).mpr hstrict
  by_contra! hh
  have hp := mul_nonneg (show 0≤wangRho-factor0 by linarith)
    (show 0≤wangRho+factor0 by linarith [factor0_pos.1])
  nlinarith only [hp,hsq]

/-- Distinct rational thresholds. The stronger half-weight bound requires
   the new 5/4 cap; dropping it is a genuine failure, not just an API guard. -/
theorem dropped_half_cap_negative :
    ¬ halfBound factor1 (23/20) := by norm_num [halfBound,factor1]
#print axioms half_ratio_mono
#print axioms weighted_half_bound
#print axioms factor0_mixed
#print axioms factor1_mixed
#print axioms factor0_strictly_improves_wang
#print axioms dropped_half_cap_negative
end P045
