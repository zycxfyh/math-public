import FCWOW40CactusTree
import FCWOW40CactusFundamental

namespace FCWOW40CactusFundamentalAudit
open SimpleGraph FCWOW40CactusFundamental FCWOW40CactusTree

def complete4 : SimpleGraph (Fin 4) where
  Adj u v := u≠v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
instance : DecidableRel complete4.Adj := fun u v =>
  inferInstanceAs (Decidable (u≠v))

def c012 : complete4.Walk 0 0 :=
  Walk.cons (show complete4.Adj 0 1 by decide)
    (Walk.cons (show complete4.Adj 1 2 by decide)
      (Walk.cons (show complete4.Adj 2 0 by decide) Walk.nil))
def c013 : complete4.Walk 0 0 :=
  Walk.cons (show complete4.Adj 0 1 by decide)
    (Walk.cons (show complete4.Adj 1 3 by decide)
      (Walk.cons (show complete4.Adj 3 0 by decide) Walk.nil))

theorem c012_cycle : c012.IsCycle := by
  rw [Walk.isCycle_def,Walk.isTrail_def]
  exact ⟨by decide,by decide,by decide⟩
theorem c013_cycle : c013.IsCycle := by
  rw [Walk.isCycle_def,Walk.isTrail_def]
  exact ⟨by decide,by decide,by decide⟩

theorem complete4_not_cactus : ¬ CactusLiteral complete4 := by
  intro h
  have he := cactus_cycles_shared_edge h c012 c013 c012_cycle c013_cycle
    (e:=s(0,1)) (by decide) (by decide)
  have hm : s((0 : Fin 4),2)∈c012.edges := by decide
  change s((0 : Fin 4),2)∈c012.edgeSet at hm
  rw [he] at hm
  exact (by decide : s((0 : Fin 4),2)∉c013.edges) hm

example : s((0 : Fin 4),1) ∈ c012.edges ∧ s((0 : Fin 4),1) ∈ c013.edges := by decide
example : c012.edges.toFinset ≠ c013.edges.toFinset := by decide

/-- The reverse walk has exactly the same undirected cycle edge set. -/
theorem c012_reverse_same :
    c012.reverse.length=c012.length ∧ ∀ z, z∈c012.reverse.support ↔ z∈c012.support := by
  apply same_cycle_edge_length_support
  · exact c012_cycle.reverse
  · exact c012_cycle
  · exact Walk.edgeSet_reverse c012

end FCWOW40CactusFundamentalAudit

#print axioms FCWOW40CactusFundamental.same_cycle_edge_length_support
#print axioms FCWOW40CactusFundamental.cactus_cycles_shared_edge
#print axioms FCWOW40CactusFundamental.fundamental_walk_data
#print axioms FCWOW40CactusFundamental.cycle_has_nonTree_edge
#print axioms FCWOW40CactusFundamental.nonTree_edge_cycle
#print axioms FCWOW40CactusFundamental.cactus_cycle_unique_nonTree
#print axioms FCWOW40CactusTree.acyclic_with_edge_original_nat
#print axioms FCWOW40CactusTree.acyclic_connected_nontrivial_original_nat
#print axioms FCWOW40CactusFundamentalAudit.complete4_not_cactus
#print axioms FCWOW40CactusFundamentalAudit.c012_reverse_same
