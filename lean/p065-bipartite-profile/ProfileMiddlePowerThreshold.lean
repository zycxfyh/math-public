import ProfileMiddlePowerPair
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- Raising the exponent strictly favors the *smaller increase* at
the lower pair of positive-ordered bases. This MVT argument includes a=0. -/
theorem middle_ordered_increment {a b c d p q : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b≤c) (hcd : c<d)
    (hp : 0<p) (hpq : p<q)
    (hsmall : b^p-a^p≤d^p-c^p) : b^q-a^q<d^q-c^q := by
  let r : ℝ := q/p
  have hr : 1<r := (lt_div_iff₀ hp).mpr (by simpa using hpq)
  have hb : 0<b := ha.trans_lt hab
  have hc : 0<c := hb.trans_le hbc
  have hd : 0<d := hc.trans hcd
  have hAB := Real.rpow_lt_rpow ha hab hp
  have hBC := Real.rpow_le_rpow hb.le hbc hp.le
  have hCD := Real.rpow_lt_rpow hc.le hcd hp
  have hder (x : ℝ) : HasDerivAt (fun t:ℝ=>t^r) (r*x^(r-1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p:=r) (Or.inr hr.le)
  have mvt {u v : ℝ} (huv : u<v) :
      ∃ t∈Ioo u v, r*t^(r-1)=(v^r-u^r)/(v-u) :=
    exists_hasDerivAt_eq_slope _ _ huv
      (fun x _=>(hder x).continuousAt.continuousWithinAt) (fun x _=>hder x)
  obtain ⟨u,hu,hue⟩ := mvt hAB
  obtain ⟨v,hv,hve⟩ := mvt hCD
  have hu0 := (Real.rpow_nonneg ha p).trans_lt hu.1
  have huv := (hu.2.trans_le hBC).trans hv.1
  have hv0 := hu0.trans huv
  have hderlt := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hu0.le huv (by linarith : 0<r-1)) (by linarith : 0<r)
  have hfirst := mul_lt_mul_of_pos_right hderlt (sub_pos.mpr hAB)
  have hsecond := mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (by linarith : 0≤r) (Real.rpow_nonneg hv0.le (r-1)))
  have huE : r*u^(r-1)*(b^p-a^p)=(b^p)^r-(a^p)^r := by
    field_simp [sub_ne_zero.mpr hAB.ne'] at hue
    exact hue
  have hvE : r*v^(r-1)*(d^p-c^p)=(d^p)^r-(c^p)^r := by
    field_simp [sub_ne_zero.mpr hCD.ne'] at hve
    exact hve
  have H := hfirst.trans_le hsecond
  rw [huE,hvE] at H
  have he (x : ℝ) (hx : 0≤x) : (x^p)^r=x^q := by
    rw [←Real.rpow_mul hx,show p*r=q by dsimp [r]; field_simp]
  rw [he a ha,he b hb.le,he c hc.le,he d hd.le] at H
  exact H

/-- Adjacent central score differences strictly cross only once in p. -/
lemma middleStep_exponent_negative {h z : ℕ} {p q : ℝ}
    (hz : z<h/2) (hp : 0<p) (hpq : p<q)
    (hstep : middleStep h p z≤0) : middleStep h q z<0 := by
  let a := g (2*h) z
  let b := g (2*h) ((z:ℝ)+1)
  let c := g (2*h) ((h:ℝ)-z-1)
  let d := g (2*h) ((h:ℝ)-z)
  have hzR : 2*((z:ℝ)+1)≤h := by exact_mod_cast (show 2*(z+1)≤h by omega)
  have hz0 : 0≤(z:ℝ) := by positivity
  have ha : 0≤a := by dsimp [a,g]; exact mul_nonneg hz0 (by linarith)
  have hab : a<b := g_strict_mono (by linarith : (z:ℝ)<z+1) (by linarith)
  have hbc : b≤c := g_mono (by linarith : (z:ℝ)+1≤h-z-1) (by linarith)
  have hcd : c<d := g_strict_mono (by linarith : (h:ℝ)-z-1<h-z) (by linarith)
  have eqstep (r : ℝ) : middleStep h r z=b^r-a^r+c^r-d^r := by
    unfold middleStep middlePair F
    dsimp [a,b,c,d]
    rw [show (h:ℝ)-(z+1)=h-z-1 by ring]
    ring
  rw [eqstep] at hstep ⊢
  linarith only [middle_ordered_increment ha hab hbc hcd hp hpq (by linarith only [hstep])]

lemma middlePair_two (h x : ℝ) :
    middlePair h 2 x=h^4+2*(x*(h-x))^2 := by
  simp [middlePair,F,g,Real.rpow_two] <;> ring

lemma middleStep_two_positive {h z : ℕ} (hz : z<h/2) :
    0<middleStep h 2 z := by
  have hh : 2*((z:ℝ)+1)≤h := by exact_mod_cast (show 2*(z+1)≤h by omega)
  have hz0 : 0≤(z:ℝ) := by positivity
  have ha : 0≤(z:ℝ)*((h:ℝ)-z) := mul_nonneg hz0 (by linarith)
  have hb : (z:ℝ)*(h-z)<(z+1)*(h-(z+1)) := by nlinarith
  have hc := mul_pos (sub_pos.mpr hb)
    (show 0<((z:ℝ)+1)*(h-(z+1))+z*(h-z) by linarith)
  unfold middleStep
  rw [middlePair_two,middlePair_two]
  nlinarith only [hc]

lemma middleStep_continuousOn (h z : ℕ) :
    ContinuousOn (fun p=>middleStep h p z) (Icc (2:ℝ) (5/2)) := by
  have H (x : ℝ) : ContinuousOn (fun p=>F (2*h) p x) (Icc (2:ℝ) (5/2)) := by
    intro p hp
    change ContinuousWithinAt (fun r : ℝ=>g (2*h) x ^ r) _ p
    exact (Real.continuousAt_const_rpow' (show p≠0 by linarith [hp.1])).continuousWithinAt
  unfold middleStep middlePair
  exact ((H _).add (H _)).sub ((H _).add (H _))

/-- Every actual adjacent step has one exponent threshold strictly
between 2 and 5/2; the sign condition holds for all positive p. -/
theorem middleStep_threshold {h z : ℕ} (hz : z<h/2) :
    ∃ θ : ℝ, 2<θ ∧ θ<5/2 ∧ middleStep h θ z=0 ∧
      (∀ p>0, middleStep h p z≤0 ↔ θ≤p) ∧
      (∀ p>0, 0≤middleStep h p z ↔ p≤θ) := by
  have h2 := middleStep_two_positive hz
  have h5 := middleStep_high_negative (p:=5/2) (by norm_num) hz
  obtain ⟨θ,hθ,he⟩ := (intermediate_value_Icc' (by norm_num : (2:ℝ)≤5/2)
    (middleStep_continuousOn h z)) (show (0:ℝ)∈Icc (middleStep h (5/2) z) (middleStep h 2 z) from ⟨h5.le,h2.le⟩)
  change middleStep h θ z=0 at he
  have hθ0 : 2<θ := by
    rcases eq_or_lt_of_le hθ.1 with h|h
    · subst θ
      linarith only [he,h2]
    · exact h
  have hθ1 : θ<5/2 := by
    rcases eq_or_lt_of_le hθ.2 with h|h
    · rw [h] at he
      linarith only [he,h5]
    · exact h
  have hθpos : 0<θ := by linarith
  have hlt (p : ℝ) (hp : 0<p) (hpt : p<θ) : 0<middleStep h p z := by
    by_contra! hn
    have H := middleStep_exponent_negative hz hp hpt hn
    linarith only [he,H]
  have hgt (p : ℝ) (htp : θ<p) : middleStep h p z<0 :=
    middleStep_exponent_negative hz hθpos htp he.le
  refine ⟨θ,hθ0,hθ1,he,?_,?_⟩
  · intro p hp
    constructor
    · intro hn
      by_contra! h
      exact (not_lt_of_ge hn) (hlt p hp h)
    · intro hh
      rcases eq_or_lt_of_le hh with h|h
      · rw [←h,he]
      · exact (hgt p h).le
  · intro p hp
    constructor
    · intro hn
      by_contra! h
      exact (not_lt_of_ge hn) (hgt p h)
    · intro hh
      rcases eq_or_lt_of_le hh with h|h
      · rw [h,he]
      · exact (hlt p hp h).le

def middleThreshold (h : ℕ) (z : Fin (h/2)) : ℝ :=
  Classical.choose (middleStep_threshold (h:=h) (z:=z.val) z.isLt)

lemma middleThreshold_spec (h : ℕ) (z : Fin (h/2)) :
    2<middleThreshold h z ∧ middleThreshold h z<5/2 ∧
    middleStep h (middleThreshold h z) z=0 ∧
    (∀ p>0, middleStep h p z≤0 ↔ middleThreshold h z≤p) ∧
    (∀ p>0, 0≤middleStep h p z ↔ p≤middleThreshold h z) :=
  Classical.choose_spec (middleStep_threshold (h:=h) (z:=z.val) z.isLt)

/-- Strict ordering of the actual finite thresholds, so each integer
step can switch exactly once and three consecutive minimizers never tie. -/
theorem middleThreshold_strictMono (h : ℕ) : StrictMono (middleThreshold h) := by
  intro i j hij
  have hi := middleThreshold_spec h i
  have hj := middleThreshold_spec h j
  have H := middleStep_positive_propagates hi.1 (show i.val<j.val from hij)
    j.isLt hi.2.2.1.ge
  by_contra! hn
  have hneg := (hj.2.2.2.1 _ (by linarith [hi.1])).2 hn
  exact (not_lt_of_ge hneg) H

#print axioms middle_ordered_increment
#print axioms middleStep_exponent_negative
#print axioms middleStep_threshold
#print axioms middleThreshold_strictMono
end
end SparsePartition.RealPower
