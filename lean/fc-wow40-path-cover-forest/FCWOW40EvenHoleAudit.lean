/- Independent literal consumer and genuine non-cactus/forbidden-hole
   controls. A complete graph K4 illustrates the class is not contained
   in cactus; no priority claim for this previously known graph case. -/
import FCWOW40EvenHole
import FCWOW40CactusFundamentalAudit

namespace FCWOW40EvenHoleAudit
open SimpleGraph Finset FCWOW40Ambient FCWOW40EvenHole FCWOW40EndpointForest
open FCWOW40CactusFundamental FCWOW40CactusFundamentalAudit
open FCWOW40BridgeFiberStandaloneAudit FCWOW40CyclePaths

def allK4Edges : Finset (Sym2 (Fin 4)) :=
  {s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)}

theorem complete4_even_hole_free : EvenHoleFreeLiteral complete4 := by
  intro v p hp hpar
  have hmin := hp.three_le_length
  have hmax := p.support.toFinset.card_le_univ
  rw [cycle_support_card p hp,Fintype.card_fin] at hmax
  have hl : p.length=4 := by omega
  have hfull : p.support.toFinset=univ := by
    apply Finset.eq_univ_of_card
    rw [cycle_support_card p hp,hl,Fintype.card_fin]
  have hpc : p.edges.toFinset.card=4 := by
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges,hl]
  have h6 : allK4Edges.card=6 := by decide
  have hlt : p.edges.toFinset.card<allK4Edges.card := by omega
  obtain ⟨e,he,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : ∀ a b : Fin 4, s(a,b)∈allK4Edges → a≠b := by decide
  have hm : ∀ x : Fin 4, x∈p.support := fun x =>
    List.mem_toFinset.mp (by rw [hfull]; exact mem_univ _)
  revert he hn
  refine e.inductionOn ?_
  intro a b he hn
  exact ⟨a,b,hm a,hm b,hne a b he,fun hh => hn (List.mem_toFinset.mpr hh)⟩

theorem complete4_even_hole_free_not_cactus :
    EvenHoleFreeLiteral complete4 ∧ ¬CactusLiteral complete4 :=
  ⟨complete4_even_hole_free,complete4_not_cactus⟩

theorem c4_not_even_hole_free : ¬EvenHoleFreeLiteral fixtureC4 := by
  intro h
  obtain ⟨a,b,_,_,hab,hn⟩ := h fixtureCycle fixtureCycle_isCycle (by decide)
  have hall : ∀ x y : Fin 4, fixtureC4.Adj x y → s(x,y)∈fixtureCycle.edges := by decide
  exact hn (hall a b hab)

theorem complete4_original_from_even_hole_free :
    ⌈(((pathCoverNumber complete4 : ℝ)+(bipSize complete4 : ℝ)+1)/2)⌉≤
      (forestSize complete4 : ℤ) :=
  literal_ceil_of_nat _ _ _
    (even_hole_free_original_nat_of_edge complete4_even_hole_free
      (show complete4.Adj 0 1 by decide))

theorem literal_even_hole_consumer {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hE : ∀ {v : V} (p : G.Walk v v), p.IsCycle → p.length%2=0 →
      ∃ a b : V, a∈p.support ∧ b∈p.support ∧ G.Adj a b ∧ s(a,b)∉p.edges) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉≤(forestSize G : ℤ) :=
  even_hole_free_original_ceiling hG hE

example : allK4Edges.card=6 := by decide
example : ¬ (∃ x y : Fin 4, fixtureC4.Adj x y ∧ s(x,y)∉fixtureCycle.edges) := by decide

end FCWOW40EvenHoleAudit

#print axioms FCWOW40PathCoverMerge.minimum_cover_exists
#print axioms FCWOW40PathCoverMerge.path_cover_succ_le_order_of_edge
#print axioms FCWOW40PathCoverMerge.merge_cover_endpoints
#print axioms FCWOW40PathCoverMerge.minimum_cross_endpoint
#print axioms FCWOW40EndpointForest.minimum_starts_independent
#print axioms FCWOW40EndpointForest.pathCover_succ_le_forest_of_edge
#print axioms FCWOW40EvenHole.even_hole_free_induced
#print axioms FCWOW40EvenHole.shorter_cycle_of_chord
#print axioms FCWOW40EvenHole.bipartite_closed_even
#print axioms FCWOW40EvenHole.bipartite_even_hole_free_acyclic
#print axioms FCWOW40EvenHole.forest_le_bip
#print axioms FCWOW40EvenHole.bip_eq_forest_of_even_hole_free
#print axioms FCWOW40EvenHole.even_hole_free_original_nat
#print axioms FCWOW40EvenHole.even_hole_free_original_ceiling
#print axioms FCWOW40EvenHoleAudit.complete4_even_hole_free_not_cactus
#print axioms FCWOW40EvenHoleAudit.c4_not_even_hole_free
#print axioms FCWOW40EvenHoleAudit.literal_even_hole_consumer
