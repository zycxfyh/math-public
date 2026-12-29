import ProfilePowerGraph

/-! Checks using a second rounding convention and the two sides of the cubic cutoff. -/
namespace SparsePartition.RealPower.PowerAudit
noncomputable section

/-- The formula can use three adjacent floors instead of multiplicities. -/
theorem floor_minimum {p : ℝ} {m a : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) (ha : a ≤ 3*m) :
    let b := min a (3*m-a)
    minimumValue p 3 m a = some
      (if b ≤ m then
        min (F m p (b/3:ℕ) + F m p ((b+1)/3:ℕ) + F m p ((b+2)/3:ℕ)) (F m p b)
       else F m p ((b-m)/2:ℕ) + F m p ((b-m+1)/2:ℕ)) := by
  intro b
  have h : threeBalanced p m b =
      F m p (b/3:ℕ) + F m p ((b+1)/3:ℕ) + F m p ((b+2)/3:ℕ) :=
    three_rounded_eq p m (by omega) (by omega) (by omega) (by omega)
  rw [power_minimum_formula hp hm ha]
  change some (powerProfile p m b) = _
  unfold powerProfile threeOuterScore twoPower
  rw [h]

/-- At the smallest permitted part size the powered maximum is one for all p ≥ 3. -/
theorem size_two {p : ℝ} (hp : 3 ≤ p) : maximumValue p 3 2 = some 1 := by
  have h0 : p ≠ 0 := by linarith
  have hc : PowerCross p 2 1 := by
    norm_num [PowerCross,threeBalanced,F,g,Real.zero_rpow h0]
  rw [power_maximum_formula hp (by decide) hc]
  norm_num [powerPeak,threeCenterCap,threeBalanced,F,g,Real.zero_rpow h0]

lemma cube (m x : ℝ) : F m 3 x = (x*(m-x))^3 := by
  unfold F g
  rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]

/-- At 621 the right crossing shore 384 wins, by exactly 96,964,338,512. -/
theorem at621 :
    maximumValue 3 3 621 = some 753769761472512 ∧
    minimumValue 3 3 621 384 = some 753769761472512 ∧
    threeCenterCap 3 621 + 96964338512 = (753769761472512:ℝ) := by
  have hc : PowerCross 3 621 383 := by norm_num [PowerCross,threeBalanced,cube]
  rw [power_maximum_formula (le_refl _) (by decide) hc,
      power_outer_exact (m:=621) (a:=384) (le_refl 3) (by decide) (by decide)]
  norm_num [powerPeak,threeOuterScore,threeCenterCap,threeBalanced,cube,max_def,min_def]

/-- At 622 the center wins, with the two outer contenders both strictly smaller. -/
theorem at622 :
    maximumValue 3 3 622 = some 763444756676161 ∧
    threeBalanced 3 622 384 < threeCenterCap 3 622 ∧
    F 622 3 385 < threeCenterCap 3 622 := by
  have hc : PowerCross 3 622 384 := by norm_num [PowerCross,threeBalanced,cube]
  rw [power_maximum_formula (le_refl _) (by decide) hc]
  norm_num [powerPeak,threeCenterCap,threeBalanced,cube,max_def]

#print axioms floor_minimum
#print axioms size_two
#print axioms at621
#print axioms at622
end
end SparsePartition.RealPower.PowerAudit
