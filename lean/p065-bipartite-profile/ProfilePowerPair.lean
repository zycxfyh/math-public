import ProfileCubicPair
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
The cubic estimate needs only a two-point lifting argument. The smaller
new cost lies between the two old costs, and the sum does not increase.
Apply convexity to the complementary weights and use monotonicity for
the unused portion of the old sum.
-/
namespace SparsePartition.RealPower
noncomputable section

lemma pair_power_lift {a b c d r : ℝ} (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hac : a ≤ c) (hcb : c ≤ b)
    (hs : c + d ≤ a + b) : c ^ r + d ^ r ≤ a ^ r + b ^ r := by
  have hr0 : 0 ≤ r := by linarith
  rcases eq_or_lt_of_le (hac.trans hcb) with he|hlt
  · exact add_le_add (Real.rpow_le_rpow (ha.trans hac) (by linarith) hr0)
      (Real.rpow_le_rpow hd (by linarith) hr0)
  let t := (c-a)/(b-a)
  have hpos : 0 < b-a := sub_pos.mpr hlt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hac) hpos.le
  have ht' : 0 ≤ 1-t :=
    sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  have htval : t*(b-a) = c-a := div_mul_cancel₀ _ hpos.ne'
  have ha' : a ∈ Set.Ici (0:ℝ) := ha
  have hb' : b ∈ Set.Ici (0:ℝ) := ha.trans hlt.le
  have h₁ := (convexOn_rpow hr).2 ha' hb' ht' ht (by ring)
  have h₂ := (convexOn_rpow hr).2 ha' hb' ht ht' (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1-t)*a + t*b = c by nlinarith only [htval]] at h₁
  have h₃ := Real.rpow_le_rpow hd
    (show d ≤ t*a + (1-t)*b by nlinarith only [htval,hs]) hr0
  exact (add_le_add h₁ (h₃.trans h₂)).trans_eq (by ring)

def twoPower (p : ℝ) (m b : ℕ) : ℝ :=
  F m p (b/2:ℕ) + F m p ((b+1)/2:ℕ)

lemma power_cost_nonneg {m x : ℕ} (p : ℝ) (hx : x ≤ m) : 0 ≤ F m p x :=
  Real.rpow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx))) _

lemma power_low_mono {p : ℝ} {m x y : ℕ} (hp : 1 ≤ p)
    (hxy : x ≤ y) (hy : 2*y ≤ m) : F m p x ≤ F m p y := by
  rcases eq_or_lt_of_le hxy with rfl|h
  · exact le_rfl
  exact (low_strict (m:=(m:ℝ)) (x:=x) (y:=y) hp (by positivity)
    (by exact_mod_cast h) (by exact_mod_cast hy)).le

lemma cube_lift_eq {m x : ℕ} (p : ℝ) (hx : x ≤ m) :
    F m 3 x ^ (p/3) = F m p x := by
  have h : 0 ≤ g m x := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx))
  unfold F
  rw [← Real.rpow_mul h,show (3:ℝ)*(p/3) = p by ring]

/-- The optimal integer split of a mass at most half is the rounded half split. -/
theorem two_power_lower {p : ℝ} {m b x y : ℕ} (hp : 3 ≤ p) (hm : 0 < m)
    (hb : 2*b ≤ m) (hs : x+y = b) :
    twoPower p m b ≤ F m p x + F m p y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm (F m p x)]
    exact this (by omega) (by omega)
  have h := pair_power_lift (show 1 ≤ p / 3 by linarith)
    (power_cost_nonneg (m:=m) (x:=x) 3 (by omega))
    (power_cost_nonneg (m:=m) (x:=(b+1)/2) 3 (by omega))
    (power_low_mono (y:=b/2) (by norm_num : (1:ℝ) ≤ 3) (by omega) (by omega))
    (power_low_mono (y:=y) (by norm_num : (1:ℝ) ≤ 3) (by omega) (by omega))
    (two_balanced_cube_lower hm hb hs)
  rw [cube_lift_eq (x:=b/2) p (by omega),cube_lift_eq (x:=(b+1)/2) p (by omega),
    cube_lift_eq (x:=x) p (by omega),cube_lift_eq (x:=y) p (by omega)] at h
  exact h

lemma two_power_trim {p : ℝ} {m b x y : ℕ} (hp : 3 ≤ p) (hm : 0 < m)
    (hb : 2*b ≤ m) (hxy : b ≤ x+y) (hx : 2*x ≤ m) (hy : 2*y ≤ m) :
    twoPower p m b ≤ F m p x + F m p y := by
  let u := min b x
  let v := b-u
  have hu : u ≤ x := min_le_right _ _
  have hv : v ≤ y := by dsimp [u,v]; omega
  have huv : u+v = b := by dsimp [u,v]; omega
  have hp1 : 1 ≤ p := by linarith
  exact (two_power_lower hp hm hb huv).trans
    (add_le_add (power_low_mono hp1 hu hx) (power_low_mono hp1 hv hy))

#print axioms pair_power_lift
#print axioms two_power_lower
#print axioms two_power_trim
end
end SparsePartition.RealPower
