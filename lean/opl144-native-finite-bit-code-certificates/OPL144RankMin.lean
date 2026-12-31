import OPL144NativeSpaces
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace OPL144
open Module

noncomputable section

abbrev F := ZMod 2
variable {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]

def firstZero (W : Submodule F (K × K)) : Prop :=
  ∀ w ∈ W, w.1 = 0

def secondZero (W : Submodule F (K × K)) : Prop :=
  ∀ w ∈ W, w.2 = 0

/-- Rank-one factor ranks of the coordinate projections. -/
noncomputable def projectionRank (W : Submodule F (K × K)) : Nat :=
  by classical exact (if firstZero W then 0 else 1) + (if secondZero W then 0 else 1)

theorem projectionRank_le_two (W : Submodule F (K × K)) : projectionRank W ≤ 2 := by
  classical
  unfold projectionRank
  split <;> split <;> decide

theorem projectionRank_bot : projectionRank (⊥ : Submodule F (K × K)) = 0 := by
  classical
  have h1 : firstZero (⊥ : Submodule F (K × K)) := by
    intro w hw
    have : w = 0 := by simpa using hw
    simp [this]
  have h2 : secondZero (⊥ : Submodule F (K × K)) := by
    intro w hw
    have : w = 0 := by simpa using hw
    simp [this]
  simp [projectionRank,h1,h2]

theorem projectionRank_pos {W : Submodule F (K × K)} (hW : W ≠ ⊥) :
    0 < projectionRank W := by
  classical
  by_cases h1 : firstZero W
  · by_cases h2 : secondZero W
    · exfalso
      apply hW
      apply le_antisymm _ bot_le
      intro w hw
      simpa using (show w = 0 from Prod.ext (h1 w hw) (h2 w hw))
    · simp [projectionRank,h1,h2]
  · by_cases h2 : secondZero W <;> simp [projectionRank,h1,h2]

/-- Literal direct-sum rank objective for the two rank-one factors.
    The feasible subspaces X range over ALL native submodules below W. -/
def sumRankValues (W : Submodule F (K × K)) : Set Nat :=
  {a | ∃ X : Submodule F (K × K), X ≤ W ∧
    a = finrank F W - finrank F X + projectionRank X}

theorem sumRank_least (W : Submodule F (K × K)) :
    IsLeast (sumRankValues W) (min (finrank F W) (projectionRank W)) := by
  classical
  constructor
  · by_cases h : finrank F W ≤ projectionRank W
    · refine ⟨⊥,bot_le,?_⟩
      simp [min_eq_left h,projectionRank_bot]
    · refine ⟨W,le_rfl,?_⟩
      simp [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  · rintro a ⟨X,hX,rfl⟩
    by_cases h0 : X = ⊥
    · subst X
      simp [projectionRank_bot]
    · by_cases he : X = W
      · subst X
        simp
      · have hle : finrank F X ≤ finrank F W := Submodule.finrank_mono hX
        have hlt : finrank F X < finrank F W := by
          by_contra h
          exact he (Submodule.eq_of_le_of_finrank_le hX (Nat.le_of_not_gt h))
        have hp := projectionRank_pos h0
        have h2 := projectionRank_le_two W
        omega

end
end OPL144
