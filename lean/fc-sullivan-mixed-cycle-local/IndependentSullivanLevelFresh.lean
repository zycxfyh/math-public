import FCSullivanGraphLevelAudit
open FCSullivanGraph FCSullivanLocal
namespace IndependentSullivanLevel
variable {V : Type*}
theorem original_strong_bound [Fintype V] (G : Digraph V) (m : Nat)
    (hm : 6 ≤ m)
    (hf : ∀ (n : Nat) (p : Fin (n+1) → V), n < m →
      (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
      ¬ G.Adj (p (Fin.last n)) (p 0))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (hcyc : ∃ a, Relation.TransGen G.Adj a a)
    (hstrong : ∀ a b, Relation.ReflTransGen G.Adj a b) :
    Fintype.card V ≤ m+2 :=
  original_strong_order_bound G m hm hf hcap hcyc hstrong

theorem actual_level_paths [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    {x y : V} (hp : Relation.ReflTransGen G.Adj x y) :
    graphLevel G c x ≤ graphLevel G c y :=
  reach_level_mono G.Adj (graphLevel G c) (graph_level_mono hm hL h c hinj hc hcap) hp
end IndependentSullivanLevel
#print axioms FCSullivanGraph.cycle_level_one
#print axioms FCSullivanGraph.graph_level_cases
#print axioms FCSullivanGraph.mixed_forces_shorter
#print axioms FCSullivanGraph.graph_level_mono
#print axioms FCSullivanGraph.cycle_mutual_reach_middle
#print axioms FCSullivanGraph.strong_cycle_order_bound
#print axioms FCSullivanGraph.original_strong_order_bound
#print axioms FCSullivanGraph.fixture_sending_level
#print axioms FCSullivanGraph.fixture_receiving_level
#print axioms FCSullivanGraph.fixture_mono
#print axioms FCSullivanGraph.fixture_path_forward
#print axioms FCSullivanGraph.fixture_no_backward
#print axioms FCSullivanGraph.fixture_order_large
#print axioms IndependentSullivanLevel.original_strong_bound
#print axioms IndependentSullivanLevel.actual_level_paths
