import FCSullivanGraphAudit
open FCSullivanGraph FCSullivanLocal
namespace IndependentSullivanGraph
variable {V : Type*}
theorem exact_original_free (G : Digraph V) (m : Nat) :
    (∀ (n : Nat) (p : Fin (n+1) → V), n < m →
       (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
       ¬ G.Adj (p (Fin.last n)) (p 0)) ↔
    ∀ n, 0 < n → n ≤ m → ∀ a, ¬ WalkLen G n a a :=
  original_free_iff_no_positive_closed_walk G m
theorem actual_cycle_bound [Fintype V] (G : Digraph V) (m : Nat)
    (hm : 6 ≤ m) (hf : OriginalFree G m)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (hcyc : ∃ a, Relation.TransGen G.Adj a a) :
    ∃ L, (L = m+1 ∨ L = m+2) ∧ ShortestClosed G L ∧
      ∃ c : Fin L → V, Function.Injective c ∧
        (∀ i, G.Adj (c i) (c (cyclicNext i))) ∧
        (∀ i j, G.Adj (c i) (c j) → j = cyclicNext i) :=
  shortest_cycle_under_missing_cap G m hm hf hcap hcyc
theorem actual_exterior_mixed_unique [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L) (c : Fin L → V)
    (hinj : Function.Injective c) (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x y : V) (hx : ∀ i, x ≠ c i) (hy : ∀ i, y ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (hyo : (outOnCycle G c y).Nonempty) (hyi : (inOnCycle G c y).Nonempty) :
    x = y :=
  actual_mixed_unique hm hL h c hinj hc hcap x y hx hy hxo hxi hyo hyi
end IndependentSullivanGraph
#print axioms FCSullivanGraph.walk_refl
#print axioms FCSullivanGraph.walk_snoc
#print axioms FCSullivanGraph.walk_cons
#print axioms FCSullivanGraph.walk_reaches
#print axioms FCSullivanGraph.positive_walk_reaches
#print axioms FCSullivanGraph.transGen_walk
#print axioms FCSullivanGraph.original_free_iff_no_positive_closed_walk
#print axioms FCSullivanGraph.shortest_closed_exists
#print axioms FCSullivanGraph.shortest_length_gt
#print axioms FCSullivanGraph.advance_zero
#print axioms FCSullivanGraph.advance_step
#print axioms FCSullivanGraph.distance_lt_length
#print axioms FCSullivanGraph.advance_distance
#print axioms FCSullivanGraph.distance_max_successor
#print axioms FCSullivanGraph.cycle_segment
#print axioms FCSullivanGraph.actual_cycle_orbit
#print axioms FCSullivanGraph.shortest_cycle_representation
#print axioms FCSullivanGraph.shortest_cycle_chordless
#print axioms FCSullivanGraph.actual_mixed_distance
#print axioms FCSullivanGraph.original_mixed_card
#print axioms FCSullivanGraph.mem_nonNeighbors
#print axioms FCSullivanGraph.inner_missing_card_lower
#print axioms FCSullivanGraph.inner_missing_subset
#print axioms FCSullivanGraph.shortest_cycle_under_missing_cap
#print axioms FCSullivanGraph.mem_missingOnCycle
#print axioms FCSullivanGraph.outside_not_inner
#print axioms FCSullivanGraph.real_missing_sets_disjoint
#print axioms FCSullivanGraph.missing_on_cycle_le
#print axioms FCSullivanGraph.actual_mixed_missing_lower
#print axioms FCSullivanGraph.actual_mixed_unique
#print axioms FCSullivanGraph.cycle7_closed_walk
#print axioms FCSullivanGraph.literal_cycle7_not_free7
#print axioms FCSullivanGraph.chord7_closed_walk6
#print axioms FCSullivanGraph.literal_chord7_not_free6
#print axioms FCSullivanGraph.forward_orientation_control
#print axioms IndependentSullivanGraph.exact_original_free
#print axioms IndependentSullivanGraph.actual_cycle_bound
#print axioms IndependentSullivanGraph.actual_exterior_mixed_unique
