import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
Candidate (not yet compiled), for Lean 4.35.0 and Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.

Finite forests need not be connected. We use the pinned longest-path
theorem in SimpleGraph.Paths, and path uniqueness for acyclic graphs
from SimpleGraph.Acyclic. In particular, the endpoint argument below
does not require a nonempty or nontrivial path.
-/

namespace ForestPeel
open SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex has at most one neighbor within the specified finite set.
This relation is convenient for induction on genuine vertex subsets. -/
def AtMostOneNeighbor (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x = y

/-- Even a disconnected nonempty finite forest has a vertex with at
most one neighbor. The selected path may have length zero. -/
theorem exists_peel_vertex (G : SimpleGraph V) [Nonempty V]
    (ha : G.IsAcyclic) :
    ∃ a : V, ∀ x y : V, G.Adj a x → G.Adj a y → x = y := by
  classical
  obtain ⟨a, b, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hneighbor (w : V) (haw : G.Adj a w) : w = p.snd := by
    have hmem : w ∈ p.support := by
      by_contra hnot
      have hp' : (p.cons haw.symm).IsPath := hp.cons hnot
      have hle := hmax w b (p.cons haw.symm) hp'
      rw [SimpleGraph.Walk.length_cons] at hle
      omega
    exact ha.eq_snd_of_adj_start hp haw hmem
  exact ⟨a, fun x y hx hy => (hneighbor x hx).trans (hneighbor y hy).symm⟩

/-- The identical statement in Mathlib's native degree language. -/
theorem exists_degree_le_one (G : SimpleGraph V) [Nonempty V]
    [DecidableRel G.Adj] (ha : G.IsAcyclic) :
    ∃ a : V, G.degree a ≤ 1 := by
  obtain ⟨a, h⟩ := exists_peel_vertex G ha
  refine ⟨a, ?_⟩
  change (G.neighborFinset a).card ≤ 1
  exact Finset.card_le_one.mpr (fun x hx y hy =>
    h x y ((G.mem_neighborFinset a x).mp hx) ((G.mem_neighborFinset a y).mp hy))

/-- Every nonempty induced finite vertex set in a forest has a peel
vertex, with the neighbor relation measured inside that very set. -/
theorem exists_induced_peel (G : SimpleGraph V) (ha : G.IsAcyclic)
    (S : Finset V) (hs : S.Nonempty) :
    ∃ a ∈ S, AtMostOneNeighbor G S a := by
  classical
  obtain ⟨z, hz⟩ := hs
  letI : Nonempty (S : Set V) := ⟨⟨z, hz⟩⟩
  letI : Fintype (S : Set V) := Fintype.ofFinite _
  obtain ⟨a, h⟩ := exists_peel_vertex (G.induce (S : Set V))
    (ha.induce (S : Set V))
  refine ⟨a.val, a.property, ?_⟩
  intro x hx y hy hax hay
  have he : (⟨x,hx⟩ : (S : Set V)) = ⟨y,hy⟩ :=
    h ⟨x,hx⟩ ⟨y,hy⟩ (by exact hax) (by exact hay)
  exact congrArg Subtype.val he

/-- Same induced statement using the cardinality of the actual
neighbors in the current finite vertex set. -/
theorem exists_induced_neighbor_card_le_one (G : SimpleGraph V)
    [DecidableRel G.Adj] (ha : G.IsAcyclic) (S : Finset V)
    (hs : S.Nonempty) :
    ∃ a ∈ S, (S.filter (G.Adj a)).card ≤ 1 := by
  obtain ⟨a, haS, h⟩ := exists_induced_peel G ha S hs
  refine ⟨a, haS, Finset.card_le_one.mpr ?_⟩
  intro x hx y hy
  exact h x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-- Reverse leaf-deletion order as an inductive interface. Empty
components and new isolated roots are permitted. Each insertion adds
one previously absent vertex with at most one earlier neighbor. -/
inductive LeafOrder (G : SimpleGraph V) : Finset V → Prop
  | empty : LeafOrder G ∅
  | attach {S : Finset V} {a : V} :
      LeafOrder G S → a ∉ S → AtMostOneNeighbor G S a →
      LeafOrder G (insert a S)

/-- Native certificate that every finite induced forest has a complete
reverse leaf-deletion order. This uses no connectedness premise. -/
theorem leafOrder_of_acyclic (G : SimpleGraph V) (ha : G.IsAcyclic)
    (S : Finset V) : LeafOrder G S := by
  classical
  suffices h : ∀ n : ℕ, ∀ T : Finset V, T.card = n → LeafOrder G T by
    exact h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn
    by_cases hne : T.Nonempty
    · obtain ⟨a, haT, hau⟩ := exists_induced_peel G ha T hne
      have hlt : (T.erase a).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem haT
      have hprev : LeafOrder G (T.erase a) :=
        ih _ hlt (T.erase a) rfl
      have hleft : AtMostOneNeighbor G (T.erase a) a := by
        intro x hx y hy hax hay
        exact hau x (Finset.mem_of_mem_erase hx)
          y (Finset.mem_of_mem_erase hy) hax hay
      have hadded : LeafOrder G (insert a (T.erase a)) :=
        LeafOrder.attach hprev (Finset.notMem_erase a T) hleft
      rw [Finset.insert_erase haT] at hadded
      exact hadded
    · have he : T = ∅ := by
        by_contra hn'
        exact hne (Finset.nonempty_iff_ne_empty.mpr hn')
      rw [he]
      exact LeafOrder.empty

/-- Anti-vacuity: an edgeless graph on three vertices gives a
full forest order (three separate isolated components). -/
theorem isolated_components_control :
    LeafOrder (⊥ : SimpleGraph (Fin 3)) Finset.univ :=
  leafOrder_of_acyclic _ SimpleGraph.isAcyclic_bot _

/-- Negative control: the complete graph on three vertices has no
vertex with at most one neighbor in its entire vertex set. -/
theorem triangle_peel_negative :
    ¬ ∃ a : Fin 3, AtMostOneNeighbor
      (SimpleGraph.completeGraph (Fin 3)) Finset.univ a := by
  unfold AtMostOneNeighbor
  decide

#print axioms exists_peel_vertex
#print axioms exists_degree_le_one
#print axioms exists_induced_peel
#print axioms exists_induced_neighbor_card_le_one
#print axioms leafOrder_of_acyclic
#print axioms isolated_components_control
#print axioms triangle_peel_negative
end
end ForestPeel
