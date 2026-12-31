import FCSullivanGraphWindowAudit
open FCSullivanGraph FCSullivanLocal
namespace IndependentSullivanWindow
variable {V : Type*}
theorem mixed_sending_forbidden [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x a : V) (hxa : x ≠ a) (hx : ∀ i, x ≠ c i) (ha : ∀ i, a ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (haPure : ∀ i, ¬ G.Adj (c i) a) :
    ¬ G.Adj x a :=
  actual_no_mixed_to_sending hm hL h c hinj hc hcap x a hxa hx ha hxo hxi haPure

theorem receiving_mixed_forbidden [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x b : V) (hxb : x ≠ b) (hx : ∀ i, x ≠ c i) (hb : ∀ i, b ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (hbPure : ∀ i, ¬ G.Adj b (c i)) :
    ¬ G.Adj b x :=
  actual_no_receiving_to_mixed hm hL h c hinj hc hcap x b hxb hx hb hxo hxi hbPure
end IndependentSullivanWindow
#print axioms FCSullivanGraph.forward_distance_retreat
#print axioms FCSullivanGraph.forward_distance_advance
#print axioms FCSullivanGraph.back_window_card
#print axioms FCSullivanGraph.forward_window_card
#print axioms FCSullivanGraph.back_window_distance
#print axioms FCSullivanGraph.forward_window_distance
#print axioms FCSullivanGraph.actual_no_mixed_to_sending
#print axioms FCSullivanGraph.actual_no_receiving_to_mixed
#print axioms FCSullivanGraph.backward_wrap_control
#print axioms FCSullivanGraph.no_backward_far_control
#print axioms FCSullivanGraph.forward_wrap_control
#print axioms FCSullivanGraph.no_forward_far_control
#print axioms IndependentSullivanWindow.mixed_sending_forbidden
#print axioms IndependentSullivanWindow.receiving_mixed_forbidden
