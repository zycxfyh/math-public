import FCWOW40ConnectedEndpoints
import FCWOW40EvenHole
import FCWOW40OddBipartiteAudit

namespace FCWOW40ConnectedEndpointsAudit
open SimpleGraph Finset FCWOW40Ambient FCWOW40PathCoverMerge
open FCWOW40FlexibleEndpoint FCWOW40ConnectedEndpoints FCWOW40EvenHole
open FCWOW40OddBipartiteAudit

def triPath : tri.Walk 0 2 :=
  Walk.cons (show tri.Adj 0 1 by decide)
    (Walk.cons (show tri.Adj 1 2 by decide) Walk.nil)

theorem tri_middle_can_start :
    ∃ w : Fin 3, ∃ q : tri.Walk 1 w, q.IsPath ∧
      q.support.toFinset=triPath.support.toFinset :=
  path_start_flexible_of_adjacent triPath (Walk.IsPath.mk' (by decide))
    (show tri.Adj 0 2 by decide) (by decide)

/-- The connectivity requirement is genuine: one edge and one isolated
    vertex give p=2 but f≤3, so p+2≤f would fail. -/
def edgeAndIsolate : SimpleGraph (Fin 3) where
  Adj u v := (u=0 ∧ v=1) ∨ (u=1 ∧ v=0)
  symm := ⟨fun _ _ h => Or.elim h (fun h => Or.inr ⟨h.2,h.1⟩)
    (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h0,h1⟩|⟨h1,h0⟩ <;>
      exact (by decide : (0:Fin 3)≠1) (h0.symm.trans h1)⟩

instance : DecidableRel edgeAndIsolate.Adj := fun u v =>
  inferInstanceAs (Decidable ((u=0 ∧ v=1) ∨ (u=1 ∧ v=0)))

theorem isolated_two : edgeAndIsolate.IsIsolated 2 := by
  change ∀ v : Fin 3, ¬edgeAndIsolate.Adj 2 v
  decide

theorem edge_isolate_not_connected : ¬ edgeAndIsolate.Connected := by
  intro h
  obtain ⟨p⟩ := h 2 0
  exact (by decide : (2:Fin 3)≠0)
    (Walk.nil_of_isIsolated_of_mem_support isolated_two p.start_mem_support).eq

theorem edge_isolate_pathCover_two : pathCoverNumber edgeAndIsolate=2 := by
  have hup := path_cover_succ_le_order_of_edge
    (show edgeAndIsolate.Adj 0 1 by decide)
  rw [Fintype.card_fin] at hup
  obtain ⟨P,hP,hcard⟩ := minimum_cover_exists edgeAndIsolate
  have hlo : 2≤P.card := by
    by_contra hn
    have hc : P.card≤1 := by omega
    obtain ⟨A,hA,h0⟩ := mem_biUnion.mp (hP.2.1 (mem_univ (0:Fin 3)))
    obtain ⟨B,hB,h2⟩ := mem_biUnion.mp (hP.2.1 (mem_univ (2:Fin 3)))
    have he : A=B := Finset.card_le_one.mp hc A hA B hB
    rw [← he] at h2
    obtain ⟨u,v,p,hp,hs⟩ := hP.2.2 A hA
    have hs0 : (0:Fin 3)∈p.support := List.mem_toFinset.mp (hs ▸ h0)
    have hs2 : (2:Fin 3)∈p.support := List.mem_toFinset.mp (hs ▸ h2)
    have hp0 := Walk.nil_of_isIsolated_of_mem_support isolated_two hs2
    rw [Walk.nil_iff_support_eq.mp hp0] at hs0 hs2
    have h0u : (0:Fin 3)=u := by simpa using hs0
    have h2u : (2:Fin 3)=u := by simpa using hs2
    exact (by decide : (0:Fin 3)≠2) (h0u.trans h2u.symm)
  omega

theorem edge_isolate_refutes_unguarded :
    ¬(pathCoverNumber edgeAndIsolate+2≤forestSize edgeAndIsolate) := by
  have hf := (forest_le_bip edgeAndIsolate).trans (bip_size_le_univ edgeAndIsolate)
  rw [Fintype.card_fin] at hf
  rw [edge_isolate_pathCover_two]
  omega

example : triPath.support=[0,1,2] := by decide
example : edgeAndIsolate.Adj 0 1 ∧ ¬edgeAndIsolate.Adj 2 0 := by decide

end FCWOW40ConnectedEndpointsAudit

#print axioms FCWOW40FlexibleEndpoint.path_start_flexible_of_adjacent
#print axioms FCWOW40ConnectedEndpoints.piece_all_starts
#print axioms FCWOW40ConnectedEndpoints.minimum_piece_endpoints_nonadjacent
#print axioms FCWOW40ConnectedEndpoints.connected_cover_has_separate_endpoints
#print axioms FCWOW40ConnectedEndpoints.connected_independent_succ
#print axioms FCWOW40ConnectedEndpoints.independent_insert_forest
#print axioms FCWOW40ConnectedEndpoints.connected_pathCover_add_two_le_forest
#print axioms FCWOW40ConnectedEndpointsAudit.tri_middle_can_start
#print axioms FCWOW40ConnectedEndpointsAudit.edge_isolate_not_connected
#print axioms FCWOW40ConnectedEndpointsAudit.edge_isolate_pathCover_two
#print axioms FCWOW40ConnectedEndpointsAudit.edge_isolate_refutes_unguarded
