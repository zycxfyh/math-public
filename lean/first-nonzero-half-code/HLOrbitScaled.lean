import HLOrbitLattice

/- Candidate, not checked. Quantitative finite-grid construction only. -/
namespace HLHalf.Scaled
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice

noncomputable def floorVector (h : ℝ) (x : Vec n) : Fin n → Int :=
  fun i => ⌊x i / h⌋

noncomputable def roundedCode (c : Coding n) (h : ℝ) (x : Vec n) : Vec n :=
  scale h (natReal (vectorCode c (floorVector h x)))

theorem round_as_scale (h : ℝ) (x : Vec n) :
    HLHalf.Round.round h x = scale h (intReal (floorVector h x)) := by
  funext i
  unfold HLHalf.Round.round scale intReal floorVector
  exact mul_comm _ _

theorem roundedCode_nonneg (c : Coding n) (h : ℝ) (hh : 0 ≤ h) (x : Vec n) :
    ∀ i, 0 ≤ roundedCode c h x i := by
  intro i
  unfold roundedCode scale natReal
  positivity

-- On a genuine positive mesh the floor label is exactly the original integer.
theorem floorVector_scale (h : ℝ) (hh : 0 < h) (x : Fin n → Int) :
    floorVector h (scale h (intReal x)) = x := by
  funext i
  change ⌊h * (x i : ℝ) / h⌋ = x i
  rw [mul_comm h, mul_div_cancel_right₀ _ (ne_of_gt hh)]
  exact Int.floor_intCast _

theorem roundedCode_hits_grid (c : Coding n) (h : ℝ) (hh : 0 < h)
    (y : Fin n → Nat) :
    ∃ x : Fin n → Int, roundedCode c h (scale h (intReal x)) = scale h (natReal y) := by
  obtain ⟨x,hx⟩ := vectorCode_onto c y
  refine ⟨x,?_⟩
  unfold roundedCode
  rw [floorVector_scale h hh x,hx]

theorem roundedCode_bounds (c : Coding n) (h a b : ℝ)
    (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v))
    (x y : Vec n) :
    a * (signedL1 x y-2*(n:ℝ)*h) ≤ l1 (roundedCode c h x) (roundedCode c h y) ∧
    l1 (roundedCode c h x) (roundedCode c h y) ≤ b*(signedL1 x y+2*(n:ℝ)*h) := by
  apply rounded_grid_bounds h a b hh ha hb x y
  · rw [round_as_scale,round_as_scale,signed_scale h hh.le]
    unfold roundedCode
    rw [l1_scale h hh.le]
    rw [mul_left_comm a h]
    exact mul_le_mul_of_nonneg_left (lo (floorVector h x) (floorVector h y)) hh.le
  · rw [round_as_scale,round_as_scale,signed_scale h hh.le]
    unfold roundedCode
    rw [l1_scale h hh.le]
    rw [mul_left_comm b h]
    exact mul_le_mul_of_nonneg_left (hi (floorVector h x) (floorVector h y)) hh.le

#print axioms roundedCode_hits_grid
#print axioms roundedCode_nonneg
#print axioms roundedCode_bounds
end HLHalf.Scaled

