import FCSullivanGraphExteriorAudit
open FCSullivanGraph FCSullivanLocal
namespace IndependentSullivanExterior
variable {V : Type*}
theorem pure_backward_forbidden [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (a b : V) (hab : a ≠ b) (ha : ∀ i, a ≠ c i) (hb : ∀ i, b ≠ c i)
    (haPure : ∀ i, ¬ G.Adj (c i) a) (hbPure : ∀ i, ¬ G.Adj b (c i)) :
    ¬ G.Adj b a :=
  actual_no_receiving_to_sending hm hL h c hinj hc hcap a b hab ha hb haPure hbPure
end IndependentSullivanExterior
#print axioms FCSullivanGraph.saturated_outside_adjacent
#print axioms FCSullivanGraph.outside_has_neighbor
#print axioms FCSullivanGraph.other_missing_le_three
#print axioms FCSullivanGraph.shortest_forbids_triangle
#print axioms FCSullivanGraph.shortest_forbids_four
#print axioms FCSullivanGraph.actual_no_receiving_to_sending
#print axioms FCSullivanGraph.isolated_control
#print axioms IndependentSullivanExterior.pure_backward_forbidden
