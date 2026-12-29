import HLOrbitLimitBounds

/- Candidate, not checked. Pure local sheet geometry for the actual global
   sign orbit metric. No topological covering map or contradiction yet. -/
namespace HLHalf.Sheets
open HLHalf.Round HLHalf.TupleLimit

theorem nonzero_separation (x : Vec n) (hx : x ≠ 0) : 0 < l1 x (-x) := by
  by_contra! h
  have he := (l1_eq_zero_iff x (-x)).mp (le_antisymm h (l1_nonneg _ _))
  apply hx
  funext i
  have hi := congrFun he i
  change x i = -x i at hi
  change x i = 0
  linarith

-- Distances within one sufficiently small sheet use the direct alignment.
theorem same_sheet_l1 (x y z : Vec n) (r : ℝ)
    (hr : 4*r ≤ l1 x (-x)) (hy : l1 x y < r) (hz : l1 x z < r) :
    signedL1 y z = l1 y z := by
  have hnear := l1_triangle y x z
  rw [l1_comm y x] at hnear
  have h1 := l1_triangle x y (-z)
  have h2 := l1_triangle x (-z) (-x)
  rw [l1_neg,l1_comm z x] at h2
  have h : l1 y z ≤ l1 y (-z) := by linarith
  exact min_eq_left h

theorem sheets_disjoint (x z : Vec n) (r : ℝ)
    (hr : 4*r ≤ l1 x (-x)) (hp : 0 < r) :
    ¬ (l1 x z < r ∧ l1 x (-z) < r) := by
  rintro ⟨hy,hz⟩
  have ht := l1_triangle x z (-x)
  have he : l1 z (-x) = l1 x (-z) := by
    rw [← l1_neg z (-x)]
    simp only [neg_neg]
    exact l1_comm _ _
  rw [he] at ht
  linarith

theorem map_eq_iff_orbit (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a)
    (h : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b*signedL1 x y)
    (x y : Vec n) :
    g x = g y ↔ x = y ∨ x = -y := by
  constructor
  · intro he
    have hl := (h x y).1
    rw [(l1_eq_zero_iff _ _).mpr he] at hl
    have hz : signedL1 x y = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (signedL1_nonneg x y) (Ne.symm hn)
      exact (not_lt_of_ge hl) (mul_pos ha hp)
    exact (signedL1_eq_zero_iff _ _).mp hz
  · intro he
    have hu := (h x y).2
    rw [(signedL1_eq_zero_iff _ _).mpr he,mul_zero] at hu
    exact (l1_eq_zero_iff _ _).mp (le_antisymm hu (l1_nonneg _ _))

theorem map_neg (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a)
    (h : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b*signedL1 x y)
    (x : Vec n) : g (-x) = g x :=
  (map_eq_iff_orbit g a b ha h (-x) x).mpr (Or.inr rfl)

theorem same_sheet_bounds (g : Vec n → Vec n) (a b : ℝ)
    (h : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b*signedL1 x y)
    (x y z : Vec n) (r : ℝ) (hr : 4*r ≤ l1 x (-x))
    (hy : l1 x y < r) (hz : l1 x z < r) :
    a*l1 y z ≤ l1 (g y) (g z) ∧ l1 (g y) (g z) ≤ b*l1 y z := by
  simpa only [same_sheet_l1 x y z r hr hy hz] using h y z

-- Surjectivity is exactly onto the orthant, not onto all of Euclidean space.
-- Each nearby target has one and only one preimage inside the chosen sheet.
theorem nearby_unique_sheet (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a)
    (h : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b*signedL1 x y)
    (onto : ∀ y : Vec n, (∀ i, 0 ≤ y i) → ∃ z, g z = y)
    (x y : Vec n) (r : ℝ) (hr : 4*r ≤ l1 x (-x))
    (hy : ∀ i, 0 ≤ y i) (hn : l1 (g x) y < a*r) :
    ∃! z : Vec n, g z = y ∧ l1 x z < r := by
  obtain ⟨w,hw⟩ := onto y hy
  have hl := (h x w).1
  rw [hw] at hl
  have hd : signedL1 x w < r := by
    by_contra! hn'
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hn' ha.le).trans hl)) hn
  have hex : ∃ z : Vec n, g z = y ∧ l1 x z < r := by
    by_cases hd' : l1 x w ≤ l1 x (-w)
    · exact ⟨w,hw,by simpa [signedL1,min_eq_left hd'] using hd⟩
    · have hd'' : l1 x (-w) ≤ l1 x w := le_of_not_ge hd'
      exact ⟨-w,(map_neg g a b ha h w).trans hw,by simpa [signedL1,min_eq_right hd''] using hd⟩
  obtain ⟨z,hz,hball⟩ := hex
  refine ⟨z,⟨hz,hball⟩,?_⟩
  intro u hu
  have hz' := (map_eq_iff_orbit g a b ha h u z).mp (hu.1.trans hz.symm)
  have hzero := (signedL1_eq_zero_iff u z).mpr hz'
  rw [same_sheet_l1 x u z r hr hu.2 hball] at hzero
  exact (l1_eq_zero_iff _ _).mp hzero

#print axioms nonzero_separation
#print axioms same_sheet_l1
#print axioms sheets_disjoint
#print axioms map_eq_iff_orbit
#print axioms same_sheet_bounds
#print axioms nearby_unique_sheet
end HLHalf.Sheets
