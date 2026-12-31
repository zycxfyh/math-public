/- STATIC, uncompiled. Literal original `nonEdgeCount` from Formal
   Conjectures b6fe7d859c0423d83266ac31f855021101e0bb55 L69-70
   (Apache-2.0), using native old-pin Mathlib Digraph and SimpleGraph. -/
import FCSullivanGraphMiddleCut
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace FCSullivanGraph
open Finset
variable {V : Type*}

/-- Exact original unordered-pair definition, not an ordered substitute. -/
noncomputable def originalNonEdgeCount (G : Digraph V) : Nat :=
  (G.toSimpleGraphInclusiveᶜ).edgeSet.ncard

theorem missing_compl_adj (G : Digraph V) (v w : V) :
    (G.toSimpleGraphInclusiveᶜ).Adj v w ↔
      w≠v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w v := by
  rw [SimpleGraph.compl_adj,Digraph.toSimpleGraphInclusive,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne,hn⟩
    exact ⟨hne.symm,fun he => hn ⟨hne,Or.inl he⟩,fun he => hn ⟨hne,Or.inr he⟩⟩
  · rintro ⟨hne,hn1,hn2⟩
    exact ⟨hne.symm,fun he => he.2.elim hn1 hn2⟩

/-- Each unordered missing pair is counted twice by actual missing
    neighbors. Use Mathlib's native degree-sum theorem, not an axiom
    about Sym2 or any external enumeration. -/
theorem twice_gamma_eq_missing_sum [Fintype V] (G : Digraph V) :
    2*originalNonEdgeCount G = ∑ v : V, (nonNeighbors G v).card := by
  classical
  let H := G.toSimpleGraphInclusiveᶜ
  have hdeg (v : V) : (nonNeighbors G v).card = H.degree v := by
    have he : nonNeighbors G v = H.neighborFinset v := by
      ext w
      rw [mem_nonNeighbors,SimpleGraph.mem_neighborFinset]
      exact (missing_compl_adj G v w).symm
    rw [he,SimpleGraph.card_neighborFinset_eq_degree]
  symm
  calc
    ∑ v : V, (nonNeighbors G v).card = ∑ v : V, H.degree v :=
      Finset.sum_congr rfl (fun v _ => hdeg v)
    _ = 2*H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    _ = 2*originalNonEdgeCount G := by
      rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] <;> rfl

end FCSullivanGraph
