/- Fresh original-literal consumer. Unlike prior supplied-cycle fixture,
   prove the conventional cactus condition for the triangle itself and
   apply the new theorem with no supplied decomposition. -/
import FCWOW40CactusCompleteCeiling
import FCWOW40OddBipartiteAudit

namespace FCWOW40CactusCompleteAudit
open SimpleGraph Finset FCWOW40Ambient FCWOW40CactusFundamental
open FCWOW40CactusComplete FCWOW40OddBipartiteAudit

def triangleEdges : Finset (Sym2 (Fin 3)) := {s(0,1),s(0,2),s(1,2)}

theorem triangle_all_three_edges {v : Fin 3} (p : tri.Walk v v) (hp : p.IsCycle) :
    p.edges.toFinset=triangleEdges := by
  have hs : ∀ u v : Fin 3, u≠v → s(u,v)∈triangleEdges := by decide
  have hsmall : ∀ e : Sym2 (Fin 3), e∈p.edges → e∈triangleEdges := by
    intro e
    refine e.inductionOn ?_
    intro u v hm
    exact hs u v (p.adj_of_mem_edges hm).ne
  have hsub : p.edges.toFinset⊆triangleEdges := fun e he =>
    hsmall e (List.mem_toFinset.mp he)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges]
  have hcard : triangleEdges.card=3 := by decide
  rw [hcard]
  exact hp.three_le_length

theorem triangle_cactus : CactusLiteral tri := by
  intro a b p q hp hq x y hn hx hy hx' hy'
  have he := (triangle_all_three_edges p hp).trans (triangle_all_three_edges q hq).symm
  ext e
  change e∈p.edges ↔ e∈q.edges
  constructor
  · intro hm
    apply List.mem_toFinset.mp
    rw [← he]
    exact List.mem_toFinset.mpr hm
  · intro hm
    apply List.mem_toFinset.mp
    rw [he]
    exact List.mem_toFinset.mpr hm

theorem triangle_connected : tri.Connected := by
  refine ⟨?_⟩
  intro u v
  by_cases h : u=v
  · subst v
    exact Reachable.rfl
  · exact (show tri.Adj u v from h).reachable

theorem triangle_from_standard_cactus :
    ⌈(((pathCoverNumber tri : ℝ)+(bipSize tri : ℝ)+1)/2)⌉ ≤ (forestSize tri : ℤ) :=
  cactus_original_ceiling triangle_connected triangle_cactus

theorem literal_native_consumer {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hc : ∀ {a b : V} (p : G.Walk a a) (q : G.Walk b b), p.IsCycle → q.IsCycle →
      ∀ {x y : V}, x≠y → x∈p.support → y∈p.support →
        x∈q.support → y∈q.support → p.edgeSet=q.edgeSet) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉ ≤ (forestSize G : ℤ) :=
  cactus_original_ceiling hG hc

def triAtOne : tri.Walk 1 1 := triLoop.rotate 1 (by decide)
example : triAtOne.support.head?=some (1 : Fin 3) := by decide
example : triAtOne.edges.toFinset=triangleEdges := by decide

end FCWOW40CactusCompleteAudit

#print axioms FCWOW40CactusRepresentative.exists_rooted_cycle
#print axioms FCWOW40CactusRepresentative.RootedCycle.ordered_overlap
#print axioms FCWOW40CactusRepresentative.RootedCycle.covers_actual_cycle
#print axioms FCWOW40CactusComplete.outside_edge_enumeration
#print axioms FCWOW40CactusComplete.ordered_family_from_cactus
#print axioms FCWOW40CactusComplete.cactus_original_nat
#print axioms FCWOW40CactusComplete.cactus_original_ceiling
#print axioms FCWOW40CactusCompleteAudit.triangle_all_three_edges
#print axioms FCWOW40CactusCompleteAudit.triangle_cactus
#print axioms FCWOW40CactusCompleteAudit.triangle_from_standard_cactus
#print axioms FCWOW40CactusCompleteAudit.literal_native_consumer
