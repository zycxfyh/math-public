import ProfileRealPower
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SparsePartition.RealPower
noncomputable section
open Set

def middleLog (p t : ℝ) : ℝ :=
  (2-p)*Real.log t+(p-1)*(Real.log (2*t+1)-Real.log (t+2))

def middleLogD (p t : ℝ) : ℝ :=
  (2-p)/t+(p-1)*(2/(2*t+1)-1/(t+2))

def middleLogN (p t : ℝ) : ℝ :=
  2*(2-p)*(t+1/t)+7-2*p

lemma middleLog_one (p : ℝ) : middleLog p 1=0 := by
  norm_num [middleLog]

lemma middleLog_deriv (p : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (middleLog p) (middleLogD p t) t := by
  have h1 := (Real.hasDerivAt_log ht.ne').const_mul (2-p)
  have h2 := (((hasDerivAt_id t).const_mul (2:ℝ)).add_const (1:ℝ)).log
    (show (2*t+1:ℝ)≠0 by positivity)
  have h3 := ((hasDerivAt_id t).add_const (2:ℝ)).log
    (show (t+2:ℝ)≠0 by positivity)
  convert h1.add ((h2.sub h3).const_mul (p-1)) using 1
  · funext z
    rfl
  · simp [middleLogD,div_eq_mul_inv]

lemma middleLogD_eq (p : ℝ) {t : ℝ} (ht : 0<t) :
    middleLogD p t=middleLogN p t/((2*t+1)*(t+2)) := by
  unfold middleLogD middleLogN
  field_simp [ht.ne',show (2*t+1:ℝ)≠0 by positivity,
    show (t+2:ℝ)≠0 by positivity] <;> ring

/-- Numerator of the logarithmic derivative strictly decreases in t
on [1,infinity), for every p>2. -/
lemma middleLogN_strict {p s t : ℝ} (hp : 2<p) (hs : 1≤s) (hst : s<t) :
    middleLogN p t<middleLogN p s := by
  have hs0 : 0<s := by linarith
  have ht0 : 0<t := hs0.trans hst
  have hst1 : 1<s*t := by
    have h := mul_nonneg (sub_nonneg.mpr hs) ht0.le
    nlinarith only [h,hs,hst]
  have he : t+1/t-(s+1/s)=(t-s)*(s*t-1)/(s*t) := by
    field_simp [hs0.ne',ht0.ne'] <;> ring
  have hp' : 0<t+1/t-(s+1/s) := by
    rw [he]
    exact div_pos (mul_pos (sub_pos.mpr hst) (sub_pos.mpr hst1)) (mul_pos hs0 ht0)
  have hn := mul_neg_of_neg_of_pos (show 2*(2-p)<0 by linarith) hp'
  unfold middleLogN
  nlinarith only [hn]

lemma middleLog_slope {p s t : ℝ} (hs : 1≤s) (hst : s<t) :
    ∃ c∈Ioo s t, middleLogD p c=(middleLog p t-middleLog p s)/(t-s) := by
  have hc : ContinuousOn (middleLog p) (Icc s t) := by
    intro x hx
    exact (middleLog_deriv p (by linarith [hx.1])).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_slope (middleLog p) (middleLogD p) hst hc
    (fun x hx=>middleLog_deriv p (by linarith [hx.1]))

/-- After H reaches a nonpositive value beyond 1, it stays strictly
negative as t increases. No choice or approximation of its root. -/
theorem middleLog_negative_propagates {p s t : ℝ} (hp : 2<p)
    (hs : 1<s) (hst : s<t) (h : middleLog p s≤0) : middleLog p t<0 := by
  obtain ⟨c,hc,hce⟩ := middleLog_slope (p:=p) (s:=1) (by norm_num) hs
  rw [middleLog_one,sub_zero] at hce
  have hd : middleLogD p c≤0 := by
    rw [hce]
    exact div_nonpos_of_nonpos_of_nonneg h (by linarith)
  have hc0 : 0<c := by linarith [hc.1]
  rw [middleLogD_eq p hc0] at hd
  have hn : middleLogN p c≤0 := by
    have H := (div_le_iff₀ (show 0<(2*c+1)*(c+2) by positivity)).mp hd
    simpa using H
  obtain ⟨z,hz,hze⟩ := middleLog_slope (p:=p) hs.le hst
  have hz0 : 0<z := by linarith [hz.1]
  have hzN := (middleLogN_strict hp hc.1.le (hc.2.trans hz.1)).trans_le hn
  have hzD : middleLogD p z<0 := by
    rw [middleLogD_eq p hz0]
    exact div_neg_of_neg_of_pos hzN (by positivity)
  rw [hze] at hzD
  have hh := (div_lt_iff₀ (sub_pos.mpr hst)).mp hzD
  linarith only [hh,h]

/-- The balanced end is already strictly favorable for p>=5/2. -/
theorem middleLog_high_negative {p t : ℝ} (hp : 5/2≤p) (ht : 1<t) :
    middleLog p t<0 := by
  obtain ⟨c,hc,hce⟩ := middleLog_slope (p:=p) (s:=1) (by norm_num) ht
  have hc0 : 0<c := by linarith [hc.1]
  have hn : middleLogN p 1≤0 := by
    norm_num [middleLogN] <;> linarith
  have hnc := (middleLogN_strict (by linarith : 2<p) (by norm_num : (1:ℝ)≤1) hc.1).trans_le hn
  have hd : middleLogD p c<0 := by
    rw [middleLogD_eq p hc0]
    exact div_neg_of_neg_of_pos hnc (by positivity)
  rw [hce,middleLog_one,sub_zero] at hd
  have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp hd
  simpa using hh

#print axioms middleLog_deriv
#print axioms middleLogN_strict
#print axioms middleLog_negative_propagates
#print axioms middleLog_high_negative
end
end SparsePartition.RealPower
