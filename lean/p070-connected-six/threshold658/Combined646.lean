/- Select the skeleton by the residue of the part size. Both branches
   target the very same HasSPartition and IsVertexConnected predicates. -/
import ZeroGraph
set_option autoImplicit false

namespace ConnectedEdgePartitions

/-- The union of the 216- and 220-vertex skeleton guards. -/
def MixedEnough (s : ℕ) : Prop :=
  (s % 3 = 0 ∧ 648 ≤ s) ∨ (s % 3 = 1 ∧ 550 ≤ s) ∨ (s % 3 = 2 ∧ 440 ≤ s)

theorem mixed_iff (s : ℕ) : MixedEnough s ↔ ModZero.Enough s ∨ Enough s := by
  unfold MixedEnough ModZero.Enough Enough
  omega

theorem mixed_of_ge {s : ℕ} (hs : 646 ≤ s) : MixedEnough s := by
  unfold MixedEnough
  omega

/-- Exact threshold for the union of these two sufficient guards.
    This does not assert that a graph at size 645 is impossible. -/
theorem mixed_guard_tail_iff (N : ℕ) :
    (∀ s ≥ N, MixedEnough s) ↔ 646 ≤ N := by
  constructor
  · intro h
    by_contra! hn
    have bad := h 645 (by omega)
    unfold MixedEnough at bad
    omega
  · intro h s hs
    exact mixed_of_ge (le_trans h hs)

/-- Coverage includes some smaller sizes as well, down to 440 in residue two. -/
theorem exists_cubic_graph_without_partition_mixed (s : ℕ) (hs : MixedEnough s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        G.edgeSet.ncard = (if s % 3 = 0 then 215 else 219) * s ∧ ¬ HasSPartition G s := by
  by_cases hm : s % 3 = 0
  · rw [ite_eq_left hm]
    apply ModZero.exists_cubic_graph_without_partition
    unfold MixedEnough at hs
    exact ⟨hm,by omega⟩
  · rw [ite_eq_right hm]
    apply exists_cubic_graph_without_partition
    exact ((mixed_iff s).mp hs).resolve_left (fun hz => hm hz.1)

/-- Every integer part size from 646 onward admits a simple cubic counterexample.
    Use 215s edges in residue zero and 219s edges in residues one and two. -/
theorem exists_cubic_graph_without_partition_ge646 (s : ℕ) (hs : 646 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        G.edgeSet.ncard = (if s % 3 = 0 then 215 else 219) * s ∧ ¬ HasSPartition G s :=
  exists_cubic_graph_without_partition_mixed s (mixed_of_ge hs)

theorem conjecture_false_ge646 (s : ℕ) (hs : 646 ≤ s) :
    ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsEdgeConnected 3 → HasSPartition G s := by
  intro h
  obtain ⟨V,_,G,_,-,-,he,-,hn⟩ := exists_cubic_graph_without_partition_ge646 s hs
  exact hn (h V G he)

#print axioms mixed_iff
#print axioms mixed_of_ge
#print axioms mixed_guard_tail_iff
#print axioms exists_cubic_graph_without_partition_mixed
#print axioms exists_cubic_graph_without_partition_ge646
#print axioms conjecture_false_ge646
end ConnectedEdgePartitions
