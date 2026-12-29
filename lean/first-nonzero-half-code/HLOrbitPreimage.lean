import HLOrbitScaled

/- Candidate. Exact mesh preimages controlled uniformly: the missing onto
   compactness input is bounded representatives, not just dense images. -/
open scoped BigOperators
namespace HLHalf.Preimage
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice HLHalf.Scaled

noncomputable def size (x : Vec n) : ℝ := l1 x 0

theorem size_nonneg (x : Vec n) : 0 ≤ size x := l1_nonneg _ _

theorem signed_zero (x : Vec n) : signedL1 x 0 = size x := by
  simp [signedL1,size]

theorem scale_zero (h : ℝ) : scale h (0 : Vec n) = 0 := by
  funext i
  simp [scale]

theorem size_scale (h : ℝ) (hh : 0 ≤ h) (x : Vec n) :
    size (scale h x) = h * size x := by
  calc
    size (scale h x) = l1 (scale h x) (scale h (0 : Vec n)) := by rw [scale_zero]; rfl
    _ = h * size x := l1_scale h hh x 0

theorem intReal_zero : intReal (0 : Fin n → Int) = 0 := by
  funext i
  simp [intReal]

theorem floorVector_zero (h : ℝ) : floorVector h (0 : Vec n) = 0 := by
  funext i
  simp [floorVector]

theorem roundedCode_zero (c : Coding n) (h : ℝ) :
    roundedCode c h 0 = scale h (natReal (vectorCode c 0)) := by
  unfold roundedCode
  rw [floorVector_zero]

noncomputable def targetNat (h : ℝ) (y : Vec n) : Fin n → Nat :=
  fun i => (floorVector h y i).toNat

theorem targetNat_round (h : ℝ) (hh : 0 < h) (y : Vec n)
    (hy : ∀ i, 0 ≤ y i) :
    scale h (natReal (targetNat h y)) = HLHalf.Round.round h y := by
  rw [round_as_scale]
  funext i
  have hn : 0 ≤ floorVector h y i := Int.floor_nonneg.mpr (div_nonneg (hy i) hh.le)
  have hi : ((floorVector h y i).toNat : Int) = floorVector h y i := Int.toNat_of_nonneg hn
  have hc : ((floorVector h y i).toNat : ℝ) = (floorVector h y i : ℝ) := by exact_mod_cast hi
  change h * ((floorVector h y i).toNat : ℝ) =
    h * (floorVector h y i : ℝ)
  exact congrArg (fun t : ℝ => h*t) hc

theorem round_size_le (h : ℝ) (hh : 0 < h) (y : Vec n)
    (hy : ∀ i, 0 ≤ y i) : size (HLHalf.Round.round h y) ≤ size y := by
  unfold size l1
  apply Finset.sum_le_sum
  intro i _
  change |(⌊y i/h⌋:ℝ)*h - 0| ≤ |y i - 0|
  have hn : 0 ≤ (⌊y i/h⌋:ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg (hy i) hh.le))
  have hu := Int.sub_floor_div_mul_nonneg (y i) hh
  rw [sub_zero,sub_zero, abs_of_nonneg (mul_nonneg hn hh.le), abs_of_nonneg (hy i)]
  linarith

-- The source point is a genuine mesh point, so no rounding error enters
-- its inverse estimate. The sole origin drift is h times the fixed code of 0.
theorem approximate_onto_bounded (c : Coding n) (h a : ℝ) (hh : 0 < h)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (y : Vec n) (hy : ∀ i, 0 ≤ y i) :
    ∃ z : Fin n → Int,
      roundedCode c h (scale h (intReal z)) = HLHalf.Round.round h y ∧
      l1 (roundedCode c h (scale h (intReal z))) y ≤ (n:ℝ)*h ∧
      a * size (scale h (intReal z)) ≤ size y + h * size (natReal (vectorCode c 0)) := by
  obtain ⟨z,hz⟩ := vectorCode_onto c (targetNat h y)
  have he : roundedCode c h (scale h (intReal z)) = HLHalf.Round.round h y := by
    unfold roundedCode
    rw [floorVector_scale h hh z,hz,targetNat_round h hh y hy]
  refine ⟨z,he,?_ ,?_⟩
  · rw [he]
    exact round_error h hh y
  · have hlow : a * size (scale h (intReal z)) ≤
        l1 (scale h (natReal (vectorCode c z)))
           (scale h (natReal (vectorCode c 0))) := by
      rw [size_scale h hh.le,l1_scale h hh.le,mul_left_comm a h]
      apply mul_le_mul_of_nonneg_left _ hh.le
      simpa only [intReal_zero,signed_zero] using lo z 0
    rw [hz,targetNat_round h hh y hy] at hlow
    have htri := l1_triangle (HLHalf.Round.round h y) 0 (scale h (natReal (vectorCode c 0)))
    rw [l1_comm 0 (scale h (natReal (vectorCode c 0)))] at htri
    change l1 (HLHalf.Round.round h y) (scale h (natReal (vectorCode c 0))) ≤
      size (HLHalf.Round.round h y) + size (scale h (natReal (vectorCode c 0))) at htri
    rw [size_scale h hh.le] at htri
    have hsize := round_size_le h hh y hy
    linarith

#print axioms approximate_onto_bounded
#print axioms round_size_le
#print axioms roundedCode_zero
end HLHalf.Preimage

