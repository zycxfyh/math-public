import FCSullivanGraphGammaAudit
namespace IndependentSullivanGammaFresh
open Finset FCSullivanGraph FCSullivanLocal
variable {V : Type*}
theorem original_count [Fintype V] (G : Digraph V) :
    2*(G.toSimpleGraphInclusiveᶜ).edgeSet.ncard = ∑ v : V, (nonNeighbors G v).card :=
  twice_gamma_eq_missing_sum G
theorem original_induced [Fintype V] {G : Digraph V} {m : Nat}
    (hf : OriginalFree G m) (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (S : Finset V) : OriginalFree (inducedDigraph G S) m ∧
    ∀ v : S, (nonNeighbors (inducedDigraph G S) v).card ≤ m-1 :=
  ⟨induced_original_free hf S, induced_missing_cap G S m hcap⟩
theorem original_budget [Fintype V] {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) :
    2*((inducedDigraph G (levelVertices G c 0)).toSimpleGraphInclusiveᶜ).edgeSet.ncard +
    2*((inducedDigraph G (levelVertices G c 2)).toSimpleGraphInclusiveᶜ).edgeSet.ncard +
      L*(L-3) ≤ 2*(G.toSimpleGraphInclusiveᶜ).edgeSet.ncard :=
  level_gamma_budget h c hinj hc
theorem exact_fixture : (gammaFixture.toSimpleGraphInclusiveᶜ).edgeSet.ncard = 2 ∧
    (∑ v : Fin 3, (nonNeighbors gammaFixture v).card) = 4 :=
  ⟨fixture_gamma,fixture_missing_sum⟩
#print axioms FCSullivanGraph.missing_compl_adj
#print axioms FCSullivanGraph.twice_gamma_eq_missing_sum
#print axioms FCSullivanGraph.induced_original_free
#print axioms FCSullivanGraph.induced_missing_le
#print axioms FCSullivanGraph.induced_missing_cap
#print axioms FCSullivanGraph.induced_card
#print axioms FCSullivanGraph.induced_gamma_le_rooted
#print axioms FCSullivanGraph.mem_levelVertices
#print axioms FCSullivanGraph.cycle_image_missing_sum
#print axioms FCSullivanGraph.level_gamma_budget
#print axioms FCSullivanGraph.fixture_missing_zero
#print axioms FCSullivanGraph.fixture_missing_one
#print axioms FCSullivanGraph.fixture_missing_two
#print axioms FCSullivanGraph.fixture_missing_sum
#print axioms FCSullivanGraph.fixture_gamma
#print axioms FCSullivanGraph.fixture_reverse_arc_not_missing
#print axioms original_count
#print axioms original_induced
#print axioms original_budget
#print axioms exact_fixture
end IndependentSullivanGammaFresh
