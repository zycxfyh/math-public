import ProfilePowerPair

/-!
For sorted quotas x ≤ y ≤ z of sum a, there are two possibilities.
If a+z ≤ m the extreme pair has mass at most m/2. Equalizing it
decreases the spread while preserving this condition. If a+z ≥ m
the largest entry alone already costs at least the single-quota profile.
-/
namespace SparsePartition.RealPower
noncomputable section

lemma three_rounded_eq (p : ℝ) (m : ℕ) {a x y z : ℕ}
    (hs : x+y+z = a) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x+1) :
    threeBalanced p m a = F m p x + F m p y + F m p z := by
  have hd : a/3 = x := by omega
  unfold threeBalanced
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h|h|h
  · rw [show y=x by omega, show z=x by omega]
    norm_num [hd,h]
    ring
  · rw [show y=x by omega, show z=x+1 by omega]
    norm_num [hd,h]
    ring
  · rw [show y=x+1 by omega, show z=x+1 by omega]
    norm_num [hd,h]
    ring

/-- The induction parameter bounds the spread z-x. There is no cutoff in m. -/
theorem small_triple_lower {p : ℝ} {m a x y z : ℕ} (hp : 3 ≤ p) (hm : 0 < m)
    (hs : x+y+z = a) (hxy : x ≤ y) (hyz : y ≤ z) (hl : a+z ≤ m) :
    threeBalanced p m a ≤ F m p x + F m p y + F m p z := by
  suffices ∀ (n i j k : ℕ), i+j+k = a → i ≤ j → j ≤ k → a+k ≤ m → k ≤ i+n →
      threeBalanced p m a ≤ F m p i + F m p j + F m p k from
    this z x y z hs hxy hyz hl (by omega)
  intro n
  induction n with
  | zero =>
    intro i j k h h₁ h₂ _ hk
    exact (three_rounded_eq p m h h₁ h₂ (by omega)).le
  | succ n ih =>
    intro i j k h h₁ h₂ h₃ hk
    by_cases he : k ≤ i+1
    · exact (three_rounded_eq p m h h₁ h₂ he).le
    let d := (i+k)/2
    let e := (i+k+1)/2
    have hsum : d+e = i+k := by dsimp [d,e]; omega
    have hi : i < d := by dsimp [d]; omega
    have hd : d ≤ e := by dsimp [d,e]; omega
    have he' : e < k := by dsimp [e]; omega
    have hpair : F m p d + F m p e ≤ F m p i + F m p k :=
      two_power_lower hp hm (b:=i+k) (by omega) rfl
    by_cases hj : j ≤ d
    · have hnew := ih j d e (by omega) hj hd (by omega) (by omega)
      linarith only [hnew,hpair]
    by_cases hj' : e ≤ j
    · have hnew := ih d e j (by omega) hd hj' (by omega) (by omega)
      linarith only [hnew,hpair]
    have hnew := ih d j e (by omega) (by omega) (by omega) (by omega) (by omega)
    linarith only [hnew,hpair]

lemma power_ordered_lower {p : ℝ} {m a x y z : ℕ} (hp : 3 ≤ p) (hm : 0 < m)
    (ha : a ≤ m) (hs : x+y+z = a) (hxy : x ≤ y) (hyz : y ≤ z) :
    threeOuterScore p m a ≤ F m p x + F m p y + F m p z := by
  rcases le_total (a+z) m with hl|hh
  · exact (min_le_left _ _).trans (small_triple_lower hp hm hs hxy hyz hl)
  have h₁ : (z:ℝ) ≤ a := by exact_mod_cast (show z ≤ a by omega)
  have h₂ : (m:ℝ) ≤ (a:ℝ)+z := by exact_mod_cast hh
  have hbase : g m a ≤ g m z := by
    unfold g
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hsingle : F m p a ≤ F m p z := Real.rpow_le_rpow
    (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ha))) hbase (by linarith)
  have hx := power_cost_nonneg (m:=m) (x:=x) p (by omega)
  have hy := power_cost_nonneg (m:=m) (x:=y) p (by omega)
  exact (min_le_right _ _).trans (by linarith only [hx,hy,hsingle])

/-- All triples are covered, including entries above half and zero entries. -/
theorem power_triple_lower {p : ℝ} {m a x y z : ℕ} (hp : 3 ≤ p) (hm : 0 < m)
    (ha : a ≤ m) (hs : x+y+z = a) :
    threeOuterScore p m a ≤ F m p x + F m p y + F m p z := by
  have low (i j k : ℕ) (h₁ : i ≤ j) (h₂ : j ≤ k) (h : i+j+k = a) :=
    power_ordered_lower hp hm ha h h₁ h₂
  rcases le_total x y with h|h
  · rcases le_total y z with h'|h'
    · exact low x y z h h' hs
    rcases le_total x z with hl|hl
    · linarith only [low x z y hl h' (by omega)]
    · linarith only [low z x y hl h (by omega)]
  rcases le_total x z with h'|h'
  · linarith only [low y x z h h' (by omega)]
  rcases le_total y z with hl|hl
  · linarith only [low y z x hl h' (by omega)]
  · linarith only [low z y x hl h (by omega)]

#print axioms small_triple_lower
#print axioms power_triple_lower
end
end SparsePartition.RealPower
