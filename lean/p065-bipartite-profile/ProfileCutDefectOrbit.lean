import ProfileCutDefectGraph
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section
variable {a b : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

/-- Two independent cyclic shifts, not arbitrary permutations.
Only the cross-pair marginals will be claimed uniform. -/
def cutRotate (q : Fin a ⊕ Fin b→C) (s : Fin a×Fin b) :
    Fin a ⊕ Fin b→C :=
  Sum.elim (leftMap q ∘ finCycle s.1) (rightMap q ∘ finCycle s.2)

lemma cutRotate_left (q : Fin a ⊕ Fin b→C) (s : Fin a×Fin b) (i : C) :
    leftCount (cutRotate q s) i=leftCount q i :=
  fiber_permute (leftMap q) (finCycle s.1) i

lemma cutRotate_right (q : Fin a ⊕ Fin b→C) (s : Fin a×Fin b) (i : C) :
    rightCount (cutRotate q s) i=rightCount q i :=
  fiber_permute (rightMap q) (finCycle s.2) i

lemma cutRotate_balanced (q : Fin a ⊕ Fin b→C) (s : Fin a×Fin b) {m : ℕ}
    (hq : balanced m q) : balanced m (cutRotate q s) := by
  intro i
  rw [part_counts,cutRotate_left,cutRotate_right,←part_counts]
  exact hq i

lemma cutRotate_complete (q : Fin a ⊕ Fin b→C) (s : Fin a×Fin b) (i : C) :
    partEdges (completeBipartiteGraph (Fin a) (Fin b)) (cutRotate q s) i=
      partEdges (completeBipartiteGraph (Fin a) (Fin b)) q i := by
  rw [complete_part_edges,complete_part_edges,cutRotate_left,cutRotate_right]

section Positive
variable [NeZero a] [NeZero b]

lemma cutRotate_cross_left (q : Fin a ⊕ Fin b→C) (s e : Fin a×Fin b) :
    cutRotate q s (.inl e.1)=leftMap q (finCycle e.1 s.1) := by
  change leftMap q (e.1+s.1)=leftMap q (s.1+e.1)
  rw [add_comm]

lemma cutRotate_cross_right (q : Fin a ⊕ Fin b→C) (s e : Fin a×Fin b) :
    cutRotate q s (.inr e.2)=rightMap q (finCycle e.2 s.2) := by
  change rightMap q (e.2+s.2)=rightMap q (s.2+e.2)
  rw [add_comm]

/-- Exact number of shifts that put this ONE specified cross pair
in part i. No assumption on same-shore marginals. -/
lemma cutRotate_cross_count (q : Fin a ⊕ Fin b→C) (e : Fin a×Fin b) (i : C) :
    (Finset.univ.filter (fun s : Fin a×Fin b=>
      cutRotate q s (.inl e.1)=i ∧ cutRotate q s (.inr e.2)=i)).card=
      leftCount q i*rightCount q i := by
  classical
  let T : Finset (Fin a×Fin b):=Finset.univ.filter (fun s=>
    cutRotate q s (.inl e.1)=i ∧ cutRotate q s (.inr e.2)=i)
  have hmem (s : Fin a×Fin b) : s∈T ↔
      leftMap q (finCycle e.1 s.1)=i ∧ rightMap q (finCycle e.2 s.2)=i := by
    simp [T,cutRotate_cross_left,cutRotate_cross_right]
  let f : T≃Fiber (leftMap q) i × Fiber (rightMap q) i :=
    { toFun := fun s=>⟨⟨finCycle e.1 s.val.1,((hmem _).mp s.property).1⟩,
        ⟨finCycle e.2 s.val.2,((hmem _).mp s.property).2⟩⟩
      invFun := fun v=>⟨((finCycle e.1).symm v.1.val,(finCycle e.2).symm v.2.val),
        (hmem _).mpr (by simpa using And.intro v.1.property v.2.property)⟩
      left_inv := by intro s; apply Subtype.ext; simp
      right_inv := by
        intro v
        apply Prod.ext <;> apply Subtype.ext <;> simp }
  change T.card=leftCount q i*rightCount q i
  simpa [leftCount,rightCount,fiberCount] using Fintype.card_congr f

/-- The finite double count over actual missing pairs and actual shifts. -/
theorem cutRotate_missing_sum (G : SimpleGraph (Fin a ⊕ Fin b))
    (q : Fin a ⊕ Fin b→C) (i : C) :
    (∑ s : Fin a×Fin b,cutMissingPart G (cutRotate q s) i)=
      (cutMissingPairs G).card*(leftCount q i*rightCount q i) := by
  classical
  let hit (s e : Fin a×Fin b) : Prop :=
    cutRotate q s (.inl e.1)=i ∧ cutRotate q s (.inr e.2)=i
  calc
    _ = ∑ s : Fin a×Fin b,∑ e∈cutMissingPairs G,if hit s e then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [cutMissingPart,Finset.card_eq_sum_ones,Finset.sum_filter] <;> rfl
    _ = ∑ e∈cutMissingPairs G,∑ s : Fin a×Fin b,if hit s e then (1:ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _e∈cutMissingPairs G,leftCount q i*rightCount q i := by
      apply Finset.sum_congr rfl
      intro e _
      rw [←cutRotate_cross_count q e i,Finset.card_eq_sum_ones,Finset.sum_filter] <;> rfl
    _ = _ := by simp [nsmul_eq_mul]

end Positive
#print axioms cutRotate_balanced
#print axioms cutRotate_complete
#print axioms cutRotate_cross_count
#print axioms cutRotate_missing_sum
end
end SparsePartition.RealPower
