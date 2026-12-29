import ProfileMiddlePowerSign

namespace SparsePartition.RealPower
noncomputable section
open Set

def middlePair (h p x : ℝ) := F (2*h) p x + F (2*h) p (h-x)
def middlePairD (h p x : ℝ) := D (2*h) p x - D (2*h) p (h-x)

lemma middlePair_deriv {h p : ℝ} (hp : 1≤p) (x : ℝ) :
    HasDerivAt (middlePair h p) (middlePairD h p x) x := by
  have h1 := first_deriv (m:=2*h) hp x
  have h2 := (first_deriv (m:=2*h) hp (h-x)).comp x
    ((hasDerivAt_const x h).sub (hasDerivAt_id x))
  convert h1.add h2 using 1
  · funext y
    rfl
  · simp [middlePairD] <;> ring

/-- Exact derivative sign, without selecting a continuous minimizer. -/
lemma middlePair_sign {h p x : ℝ} (hp : 1≤p) (hx : 0<x) (hxh : 2*x<h) :
    (0≤middlePairD h p x ↔ 0≤middleLog p ((h-x)/x)) ∧
    (0<middlePairD h p x ↔ 0<middleLog p ((h-x)/x)) := by
  let t := (h-x)/x
  have ht : 1<t := (lt_div_iff₀ hx).mpr (by linarith)
  have ht0 : 0<t := by linarith
  let R := t*(t+2)/(2*t+1)
  have hR : 0<R := by dsimp [R]; positivity
  have hxg : 0<g (2*h) x := g_positive hx (by linarith)
  have hy : h-x=t*x := by dsimp [t]; field_simp [hx.ne'] <;> ring
  have hform : h=x*(t+1) := by nlinarith only [hy]
  have hgx : g (2*h) x=x*x*(2*t+1) := by
    rw [hform]
    unfold g
    ring
  have hgy : g (2*h) (h-x)=t*x*x*(t+2) := by
    rw [hform]
    unfold g
    ring
  have hRform : g (2*h) (h-x)=R*g (2*h) x := by
    rw [hgx,hgy]
    dsimp [R]
    field_simp [show (2*t+1:ℝ)≠0 by positivity] <;> ring
  have hYpow : g (2*h) (h-x)^(p-1)=R^(p-1)*g (2*h) x^(p-1) := by
    rw [hRform,Real.mul_rpow hR.le hxg.le]
  have hfac : middlePairD h p x=(2*p*x*g (2*h) x^(p-1))*(t-R^(p-1)) := by
    unfold middlePairD D
    rw [hYpow,show 2*h-2*x=2*t*x by nlinarith only [hy],
      show 2*h-2*(h-x)=2*x by ring]
    ring
  have hfac0 : 0<2*p*x*g (2*h) x^(p-1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith : 0<p)) hx)
      (Real.rpow_pos_of_pos hxg _)
  have hlogR : Real.log R=Real.log t+Real.log (t+2)-Real.log (2*t+1) := by
    change Real.log (t*(t+2)/(2*t+1))=_
    rw [Real.log_div (mul_ne_zero ht0.ne' (by positivity : (t+2:ℝ)≠0))
      (by positivity : (2*t+1:ℝ)≠0),Real.log_mul ht0.ne' (by positivity)]
  have hlog : middleLog p t=Real.log t-(p-1)*Real.log R := by
    rw [hlogR]
    unfold middleLog
    ring
  have hn : R^(p-1)≤t ↔ 0≤middleLog p t := by
    rw [Real.rpow_le_iff_le_log hR ht0,hlog]
    exact sub_nonneg.symm
  have hs : R^(p-1)<t ↔ 0<middleLog p t := by
    rw [Real.rpow_lt_iff_lt_log hR ht0,hlog]
    exact sub_pos.symm
  change (0≤middlePairD h p x ↔ 0≤middleLog p t) ∧
    (0<middlePairD h p x ↔ 0<middleLog p t)
  rw [hfac,←hn,←hs]
  constructor
  · constructor
    · intro H
      by_contra! he
      exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hfac0 (sub_neg.mpr he))
    · intro H
      exact mul_nonneg hfac0.le (sub_nonneg.mpr H)
  · constructor
    · intro H
      by_contra! he
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hfac0.le (sub_nonpos.mpr he))) H
    · intro H
      exact mul_pos hfac0 (sub_pos.mpr H)

/-- Positive derivative propagates to the right within the smaller
half of the pair domain, using exact sign propagation from H. -/
theorem middlePairD_positive_propagates {h p x y : ℝ} (hp : 2<p)
    (hx : 0<x) (hxy : x<y) (hy : 2*y<h)
    (hD : 0≤middlePairD h p x) : 0<middlePairD h p y := by
  have hy0 : 0<y := hx.trans hxy
  have hh : 0<h := by linarith
  have ht : (h-y)/y < (h-x)/x := by
    apply (div_lt_div_iff₀ hy0 hx).mpr
    nlinarith only [mul_pos hh (sub_pos.mpr hxy)]
  have ht0 : 1<(h-y)/y := (lt_div_iff₀ hy0).mpr (by linarith)
  have H := (middlePair_sign (by linarith : 1≤p) hx (by linarith)).1.mp hD
  have H' := (middlePair_sign (by linarith : 1≤p) hy0 hy).2
  apply H'.mpr
  by_contra! hn
  exact (not_lt_of_ge H) (middleLog_negative_propagates hp ht0 ht hn)

lemma middlePairD_high_negative {h p x : ℝ} (hp : 5/2≤p)
    (hx : 0<x) (hxh : 2*x<h) : middlePairD h p x<0 := by
  have ht : 1<(h-x)/x := (lt_div_iff₀ hx).mpr (by linarith)
  have H := middleLog_high_negative hp ht
  have H' := (middlePair_sign (by linarith : 1≤p) hx hxh).1
  by_contra! he
  exact (not_lt_of_ge (H'.mp he)) H

/-- Actual real pair cost slope over a closed interval via MVT. -/
lemma middlePair_slope {h p x y : ℝ} (hp : 1≤p) (hxy : x<y) :
    ∃ c∈Ioo x y, middlePairD h p c=(middlePair h p y-middlePair h p x)/(y-x) := by
  have hc : ContinuousOn (middlePair h p) (Icc x y) :=
    fun z _ => (middlePair_deriv hp z).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_slope (middlePair h p) (middlePairD h p)
    hxy hc (fun z _ =>middlePair_deriv hp z)

def middleStep (h : ℕ) (p : ℝ) (z : ℕ) :=
  middlePair h p ((z:ℝ)+1)-middlePair h p z

lemma middleStep_slope (h : ℕ) {p : ℝ} (hp : 1≤p) (z : ℕ) :
    ∃ c∈Ioo (z:ℝ) ((z:ℝ)+1), middlePairD h p c=middleStep h p z := by
  obtain ⟨c,hc,he⟩ := middlePair_slope (h:=h) hp (show (z:ℝ)<(z:ℝ)+1 by linarith)
  exact ⟨c,hc,by simpa [middleStep] using he⟩

/-- If an integer adjacent step is nonnegative, every later step is
strictly positive in the smaller half. In particular ties are adjacent only. -/
theorem middleStep_positive_propagates {h i j : ℕ} {p : ℝ} (hp : 2<p)
    (hij : i<j) (hj : j<h/2) (hstep : 0≤middleStep h p i) :
    0<middleStep h p j := by
  obtain ⟨x,hx,hxe⟩ := middleStep_slope h (by linarith : 1≤p) i
  obtain ⟨y,hy,hye⟩ := middleStep_slope h (by linarith : 1≤p) j
  have hi0 : (0:ℝ) ≤ i := by positivity
  have h0 : 0<x := by linarith [hx.1,hi0]
  have hcast : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
  have hxy : x<y := by linarith [hx.2,hy.1]
  have hcast' : 2*((j:ℝ)+1)≤h := by exact_mod_cast (show 2*(j+1)≤h by omega)
  rw [←hye]
  exact middlePairD_positive_propagates hp h0 hxy (by linarith [hy.2])
    (by simpa [hxe] using hstep)

theorem middleStep_high_negative {h z : ℕ} {p : ℝ} (hp : 5/2≤p) (hz : z<h/2) :
    middleStep h p z<0 := by
  obtain ⟨x,hx,he⟩ := middleStep_slope h (by linarith : 1≤p) z
  have hcast : 2*((z:ℝ)+1)≤h := by exact_mod_cast (show 2*(z+1)≤h by omega)
  rw [←he]
  have hz0 : (0:ℝ)≤z := by positivity
  exact middlePairD_high_negative hp
    (by linarith [hx.1,hz0]) (by linarith [hx.2])

#print axioms middlePair_deriv
#print axioms middlePair_sign
#print axioms middlePairD_positive_propagates
#print axioms middlePairD_high_negative
#print axioms middleStep_positive_propagates
#print axioms middleStep_high_negative
end
end SparsePartition.RealPower
