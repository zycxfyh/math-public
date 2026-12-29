import ProfileCubicLarge

namespace SparsePartition.RealPower
noncomputable section

def cubicCrossControl (m j : ℕ) : Prop :=
  2≤m ∧ m/2≤j ∧ j<m ∧ threeBalanced 3 m j≤F m 3 j ∧
  F m 3 (j+1:ℕ)≤threeBalanced 3 m (j+1) ∧
  threeBalanced 3 m j≤threeCenterCap 3 m ∧ F m 3 (j+1:ℕ)≤threeCenterCap 3 m

lemma cubicCrossControl_max {m j : ℕ} (h : cubicCrossControl m j) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  obtain ⟨hm,hj0,hj,ht,hn,hB,hS⟩ := h
  apply cubic_global_from_outer hm
  intro a ha
  exact cubic_outer_cross_bound hm hj0 hj ht hn
    ((min_le_left _ _).trans hB) ((min_le_right _ _).trans hS) a ha.le

end
end SparsePartition.RealPower
