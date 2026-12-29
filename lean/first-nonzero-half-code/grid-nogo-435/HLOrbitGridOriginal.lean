import HLOrbitGridNoGo
import Mathlib.Analysis.SpecificLimits.Basic

/- Candidate, not yet compiled. The grid theorem is a separate dependency.
   A canonical mesh and exact transfer of the original List comparisons. -/
open Filter Topology
namespace HLHalf.GridOriginal
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice HLHalf.GridNoGo

noncomputable def reciprocalMesh (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem reciprocalMesh_pos (j : ℕ) : 0 < reciprocalMesh j := by
  unfold reciprocalMesh
  positivity

theorem reciprocalMesh_le_one (j : ℕ) : reciprocalMesh j ≤ 1 := by
  unfold reciprocalMesh
  apply (div_le_iff₀ (show 0 < (j : ℝ) + 1 by positivity)).mpr
  have hj : 0 ≤ (j : ℝ) := by positivity
  linarith

theorem reciprocalMesh_tendsto : Tendsto reciprocalMesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem no_two_sided_vector_code (n : ℕ) (c : Coding (n+2))
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin (n+2) → Int, a*signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin (n+2) → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b*signedL1 (intReal u) (intReal v)) : False :=
  no_two_sided_coding_with_mesh n c reciprocalMesh a b 1
    reciprocalMesh_pos reciprocalMesh_le_one reciprocalMesh_tendsto ha hb lo hi

-- Exact original Coding, whose fixed-length/sum/fiber/onto conditions
-- are those of the already accepted HLOrbitFiber definition.
theorem no_two_sided_list_coding {n : ℕ} (hn : 2 ≤ n) (c : Coding n)
    (C D : Int) (hC : 0 ≤ C) (hD : 0 < D)
    (forward : ∀ xs ys, xs.length=n → ys.length=n →
      HLHalf.natOutDist (c.f xs) (c.f ys) ≤ C * HLHalf.quotDist xs ys)
    (reverse : ∀ xs ys, xs.length=n → ys.length=n →
      HLHalf.quotDist xs ys ≤ D * HLHalf.natOutDist (c.f xs) (c.f ys)) : False := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
  subst n
  have hCr : 0 ≤ (C : ℝ) := by exact_mod_cast hC
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  apply no_two_sided_vector_code k c (2/(D:ℝ)) (2*(C:ℝ))
    (by positivity) (by positivity)
  · intro u v
    have h := vectorCode_reverse c D reverse u v
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDr).mpr
    simpa only [mul_comm (D:ℝ)] using h
  · intro u v
    have h := vectorCode_forward c C forward u v
    calc
      _ ≤ (C:ℝ)*(2*signedL1 (intReal u) (intReal v)) := h
      _ = _ := by ring

end HLHalf.GridOriginal
