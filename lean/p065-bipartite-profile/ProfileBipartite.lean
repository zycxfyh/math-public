import ProfileAlgorithm

open scoped BigOperators
open SimpleGraph
namespace SparsePartition

theorem graphCost_mono {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {G H : SimpleGraph (A ⊕ B)} (hle : G≤H) (p : A ⊕ B→C) :
    graphCost G p≤graphCost H p := by
  classical
  unfold graphCost
  apply Finset.sum_le_sum
  intro i _
  have h : G.induce {v | p v=i} ≤ H.induce {v | p v=i} := by
    intro u v huv
    exact hle huv
  have hsub := SimpleGraph.edgeSet_mono h
  have hn := Set.ncard_le_ncard hsub
  change partEdges G p i≤partEdges H p i at hn
  have h₀ : (0:ℤ)≤partEdges G p i := by positivity
  have h₁ : (partEdges G p i:ℤ)≤partEdges H p i := by omega
  nlinarith only [sq_nonneg ((partEdges H p i:ℤ)-(partEdges G p i)),
    mul_nonneg h₀ (show 0≤(partEdges H p i:ℤ)-(partEdges G p i) by omega)]

/-- Sharp maximum of the squared ell-two objective across all graphs
    with a specified two-shore bipartition on k*m vertices.
    No asymptotic threshold is required. -/
theorem original_bipartite_maximum {k m : ℕ} (hk : k>0) (hm : m>0) :
    ∃ c, maximumValue k m=some c ∧
      (∀ a≤k*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        ∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧ graphCost G p≤c) ∧
      (∃ a≤k*m,
        (∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
          graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p=c) ∧
        ∀ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p →
          c≤graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p) := by
  obtain ⟨c,hc,hu,hl⟩ := native_maximum hk hm
  refine ⟨c,hc,?_,hl⟩
  intro a ha G hG
  obtain ⟨p,hp,hpc⟩ := hu a ha
  exact ⟨p,hp,(graphCost_mono hG p).trans hpc⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Concrete exact values in the new executable formula (not graph enumeration).
example : maximumValue 3 6 = some 81 := by decide
example : maximumValue 4 6 = some 75 := by decide
example : maximumValue 5 12 = some 1200 := by decide
example : maximumValue 7 10 = some 499 := by decide
example : minimumValue 2 9 4 = some 388 := by decide
-- Neither all-in-one nor balanced-quota-only suffices even in a bisection.
example : f 9 1+f 9 3 < f 9 4 ∧ f 9 1+f 9 3 < f 9 2+f 9 2 := by decide
-- Impossible mass, pure and one-part edge cases.
example : minimumValue 3 6 19 = none := by decide
example : minimumValue 3 6 18 = some 0 := by decide
example : minimumValue 1 9 4 = some 400 := by decide
example : ¬ (minimumValue 2 9 4=some 392) := by decide

end SparsePartition
