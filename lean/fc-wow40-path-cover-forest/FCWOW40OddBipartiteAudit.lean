import FCWOW40OddBipartite

namespace FCWOW40OddBipartiteAudit
open SimpleGraph Finset FCWOW40Ambient FCWOW40OddBipartite

def smallEdge : SimpleGraph (Fin 2) where
  Adj u v := u≠v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel smallEdge.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

theorem small_edge_cycles_even : EverySimpleCycleEven smallEdge := by
  intro v p hp
  have hmin := hp.three_le_length
  have hmax := (p.support.tail.toFinset).card_le_univ
  have hl : p.support.tail.length = p.length := by simp [List.length_tail]
  rw [List.toFinset_card_of_nodup hp.support_nodup,hl,Fintype.card_fin] at hmax
  omega

theorem small_edge_bipartite : BipartiteLiteral smallEdge :=
  bipartite_of_cycles_even small_edge_cycles_even

def backtrack : smallEdge.Walk 0 0 :=
  Walk.cons (show smallEdge.Adj 0 1 by decide)
    (Walk.cons (show smallEdge.Adj 1 0 by decide) Walk.nil)

theorem backtrack_even : backtrack.length % 2=0 :=
  every_closed_even_of_cycles_even small_edge_cycles_even backtrack

def tri : SimpleGraph (Fin 3) where
  Adj u v := u≠v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel tri.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def triLoop : tri.Walk 0 0 :=
  Walk.cons (show tri.Adj 0 1 by decide)
    (Walk.cons (show tri.Adj 1 2 by decide)
      (Walk.cons (show tri.Adj 2 0 by decide) Walk.nil))

theorem tri_loop_cycle : triLoop.IsCycle := by
  rw [Walk.isCycle_def,Walk.isTrail_def]
  exact ⟨by decide,by decide,by decide⟩

theorem tri_not_cycles_even : ¬ EverySimpleCycleEven tri := by
  intro h
  exact (by decide : ¬ (triLoop.length % 2=0)) (h triLoop tri_loop_cycle)

example : backtrack.length = 2 := by decide
example : triLoop.length = 3 := by decide

end FCWOW40OddBipartiteAudit

#print axioms FCWOW40OddBipartite.parity_simple_path
#print axioms FCWOW40OddBipartite.every_closed_even_of_cycles_even
#print axioms FCWOW40OddBipartite.bipartite_of_closed_even
#print axioms FCWOW40OddBipartite.bipartite_of_cycles_even
#print axioms FCWOW40OddBipartiteAudit.small_edge_bipartite
#print axioms FCWOW40OddBipartiteAudit.backtrack_even
#print axioms FCWOW40OddBipartiteAudit.tri_not_cycles_even
