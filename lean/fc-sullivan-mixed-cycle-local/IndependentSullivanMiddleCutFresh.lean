import FCSullivanGraphMiddleCutAudit
open FCSullivanGraph FCSullivanLocal
namespace IndependentSullivanMiddleCut
variable {V : Type*}
theorem actual_middle_rank [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ (k : Fin L) (r : V → Nat),
      ∀ a b, graphLevel G c a=1 → graphLevel G c b=1 → G.Adj a b →
        (a,b) ≠ (c k,c (cyclicNext k)) → r a < r b :=
  middle_one_cut_rank hm hL h c hinj hc hcap

theorem actual_middle_acyclic [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ k : Fin L, G.Adj (c k) (c (cyclicNext k)) ∧
      ∀ x, ¬ Relation.TransGen (fun a b =>
        graphLevel G c a=1 ∧ graphLevel G c b=1 ∧ G.Adj a b ∧
          (a,b)≠(c k,c (cyclicNext k))) x x :=
  middle_one_cut_acyclic hm hL h c hinj hc hcap
end IndependentSullivanMiddleCut
#print axioms FCSullivanGraph.cut_rank_next
#print axioms FCSullivanGraph.cut_rank_at_cut
#print axioms FCSullivanGraph.cut_rank_before_cut
#print axioms FCSullivanGraph.forward_distance_pos
#print axioms FCSullivanGraph.mixed_cut_rank_threshold
#print axioms FCSullivanGraph.middle_rank_cycle
#print axioms FCSullivanGraph.middle_rank_outside
#print axioms FCSullivanGraph.middle_rank_cycle_edge
#print axioms FCSullivanGraph.level_one_cases
#print axioms FCSullivanGraph.shortest_no_loop
#print axioms FCSullivanGraph.middle_one_cut_rank
#print axioms FCSullivanGraph.strict_rank_path
#print axioms FCSullivanGraph.middle_one_cut_acyclic
#print axioms FCSullivanGraph.singleton_in_rank_control
#print axioms FCSullivanGraph.singleton_out_rank_control
#print axioms FCSullivanGraph.fixture_cut_edge
#print axioms FCSullivanGraph.fixture_cut_rank_mono
#print axioms FCSullivanGraph.fixture_cut_acyclic
#print axioms FCSullivanGraph.fixture_wrong_cut_not_increasing
#print axioms IndependentSullivanMiddleCut.actual_middle_rank
#print axioms IndependentSullivanMiddleCut.actual_middle_acyclic
