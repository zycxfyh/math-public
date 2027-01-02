import Q810ModularChallenge

namespace Q810.ModularChallenge
open SimpleGraph
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

@[simp] theorem mem_blockSet (f : V → I) (i : I) (x : V) :
    x ∈ blockSet f i ↔ f x = i := by
  simp [blockSet]

@[simp] theorem mem_neighboringVertices (f : V → I) (Q : SimpleGraph I)
    (i : I) (x : V) : x ∈ neighboringVertices f Q i ↔ Q.Adj i (f x) := by
  classical
  simp [neighboringVertices]

@[simp] theorem mem_freeVertices (f : V → I) (Q : SimpleGraph I)
    (i : I) (x : V) : x ∈ freeVertices f Q i ↔ f x ≠ i ∧ ¬ Q.Adj i (f x) := by
  classical
  simp [freeVertices]

theorem free_subset_opposite (f : V → I) (Q : SimpleGraph I) (i : I) :
    freeVertices f Q i ⊆ Q810.opposite (blockSet f i) := by
  intro x hx
  exact (Q810.mem_opposite _ _).mpr (fun h => ((mem_freeVertices f Q i x).mp hx).1
    ((mem_blockSet f i x).mp h))

theorem block_neighbor_disjoint (f : V → I) (Q : SimpleGraph I) (i : I) :
    Disjoint (blockSet f i) (neighboringVertices f Q i) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have he := (mem_blockSet f i x).mp hx
  have ha := (mem_neighboringVertices f Q i x).mp hy
  exact ha.ne he.symm

theorem free_eq_complement (f : V → I) (Q : SimpleGraph I) (i : I) :
    freeVertices f Q i = Finset.univ \ (blockSet f i ∪ neighboringVertices f Q i) := by
  classical
  ext x
  simp [not_or]

theorem block_weight_le (f : V → I) (Q : SimpleGraph I) (i : I) :
    (blockSet f i).card + weight f Q i ≤ Fintype.card V := by
  classical
  have h := Finset.card_le_card (Finset.subset_univ (blockSet f i ∪ neighboringVertices f Q i))
  rw [Finset.card_union_of_disjoint (block_neighbor_disjoint f Q i),Finset.card_univ] at h
  exact h

theorem weight_eq_neighborSum (f : V → I) (Q : SimpleGraph I) (i : I) :
    weight f Q i = neighborSum f Q i := by
  classical
  let J : Finset I := Finset.univ.filter (fun j => Q.Adj i j)
  have hm : Set.MapsTo f (neighboringVertices f Q i : Set V) (J : Set I) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_neighboringVertices f Q i x).mp hx⟩
  change (neighboringVertices f Q i).card = J.sum (fun j => (blockSet f j).card)
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro j hj
  have ha := (Finset.mem_filter.mp hj).2
  have he : (neighboringVertices f Q i).filter (fun x => f x = j) = blockSet f j := by
    ext x
    simp only [Finset.mem_filter,mem_neighboringVertices,mem_blockSet]
    exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ ha,h⟩⟩
  rw [he]

theorem free_card (f : V → I) (Q : SimpleGraph I) (i : I) :
    (freeVertices f Q i).card = Fintype.card V - (blockSet f i).card - weight f Q i := by
  classical
  rw [free_eq_complement,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Finset.card_union_of_disjoint (block_neighbor_disjoint f Q i)]
  unfold weight
  omega

theorem weightGoal (f : V → I) (Q : SimpleGraph I) : WeightGoal f Q :=
  fun i => ⟨weight_eq_neighborSum f Q i,free_card f Q i⟩

end Q810.ModularChallenge
