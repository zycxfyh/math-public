/- UNCOMPILED. Native finite graph version of MO 210811.
   Quantitative edge-deletion criterion for a dominating edge; all real t.
   Prior: Gollin--Milanič--Ogrin arXiv:2603.05100, Lemma 4.8/Cor. 4.9. -/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic

open SimpleGraph
open scoped Classical

namespace FCDominatingToughness

variable {V : Type*} [Fintype V]

/-- Original FC counting convention, including empty induced graphs. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

def Dominating (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w : V, G.Adj w u ∨ G.Adj w v

abbrev eraseEdge (G : SimpleGraph V) (u v : V) :=
  G.deleteEdges ({s(u,v)} : Set (Sym2 V))

/-- Every component contains at least one of two named vertices. -/
theorem card_components_of_two_cover {W : Type*} (H : SimpleGraph W)
    (a b : W) (hc : ∀ x, H.Reachable x a ∨ H.Reachable x b) :
    Nat.card H.ConnectedComponent = if H.Reachable a b then 1 else 2 := by
  classical
  by_cases hr : H.Reachable a b
  · rw [if_pos hr, Nat.card_eq_one_iff_exists]
    refine ⟨H.connectedComponentMk a, ?_⟩
    intro C
    induction C using ConnectedComponent.ind with
    | _ x =>
      rcases hc x with h | h
      · exact ConnectedComponent.sound h
      · exact ConnectedComponent.sound (h.trans hr.symm)
  · rw [if_neg hr, Nat.card_eq_two_iff]
    refine ⟨H.connectedComponentMk a, H.connectedComponentMk b,
      fun h => hr (ConnectedComponent.exact h), ?_⟩
    ext C
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      induction C using ConnectedComponent.ind with
      | _ x =>
        rcases hc x with h | h
        · exact Set.mem_insert_iff.mpr (Or.inl (ConnectedComponent.sound h))
        · exact Set.mem_insert_iff.mpr
            (Or.inr (Set.mem_singleton_iff.mpr (ConnectedComponent.sound h)))

/-- Deleting a removed endpoint's edge changes no induced adjacency. -/
theorem erase_induce_eq_of_lost (G : SimpleGraph V) (u v : V) (S : Set V)
    (h : u ∈ S ∨ v ∈ S) :
    (eraseEdge G u v).induce Sᶜ = G.induce Sᶜ := by
  ext a b
  change (eraseEdge G u v).Adj (a : V) (b : V) ↔ G.Adj (a : V) (b : V)
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨And.left, fun ha => ⟨ha, ?_⟩⟩
  intro he
  have haS : (a : V) ∉ S := a.property
  have hbS : (b : V) ∉ S := b.property
  rcases Sym2.eq_iff.mp he with h₁ | h₁
  · rcases h with hu | hv
    · exact haS (h₁.1.symm ▸ hu)
    · exact hbS (h₁.2.symm ▸ hv)
  · rcases h with hu | hv
    · exact hbS (h₁.2.symm ▸ hu)
    · exact haS (h₁.1.symm ▸ hv)

theorem components_eq_of_lost (G : SimpleGraph V) (u v : V) (S : Set V)
    (h : u ∈ S ∨ v ∈ S) :
    numComponents (eraseEdge G u v) S = numComponents G S :=
  congrArg (fun K : SimpleGraph ↥(Sᶜ : Set V) => Nat.card K.ConnectedComponent)
    (erase_induce_eq_of_lost G u v S h)

/-- If both endpoints remain, a dominating edge connects the whole residual graph. -/
theorem components_before (G : SimpleGraph V) (u v : V) (he : G.Adj u v)
    (hd : Dominating G u v) (S : Set V) (hu : u ∉ S) (hv : v ∉ S) :
    numComponents G S = 1 := by
  let a : ↥(Sᶜ : Set V) := ⟨u,hu⟩
  let b : ↥(Sᶜ : Set V) := ⟨v,hv⟩
  have hab : (G.induce Sᶜ).Reachable a b :=
    SimpleGraph.Adj.reachable (show (G.induce Sᶜ).Adj a b from he)
  have hcover : ∀ x : ↥(Sᶜ : Set V), (G.induce Sᶜ).Reachable x a ∨
      (G.induce Sᶜ).Reachable x b := by
    intro x
    rcases hd (x : V) with hx | hx
    · exact Or.inl (SimpleGraph.Adj.reachable (show (G.induce Sᶜ).Adj x a from hx))
    · exact Or.inr (SimpleGraph.Adj.reachable (show (G.induce Sᶜ).Adj x b from hx))
  change Nat.card (G.induce Sᶜ).ConnectedComponent = 1
  rw [card_components_of_two_cover _ a b hcover, if_pos hab]

/-- After the edge is erased, every remaining vertex is still in one endpoint's
    component. Exactly two components exist iff the endpoints are disconnected. -/
theorem components_after (G : SimpleGraph V) (u v : V)
    (hd : Dominating G u v) (S : Set V) (hu : u ∉ S) (hv : v ∉ S) :
    numComponents (eraseEdge G u v) S =
      if ((eraseEdge G u v).induce Sᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩ then 1 else 2 := by
  classical
  let H := (eraseEdge G u v).induce Sᶜ
  let a : ↥(Sᶜ : Set V) := ⟨u,hu⟩
  let b : ↥(Sᶜ : Set V) := ⟨v,hv⟩
  change Nat.card H.ConnectedComponent = if H.Reachable a b then 1 else 2
  apply card_components_of_two_cover H a b
  intro x
  by_cases hx : (x : V) = u
  · left
    have hxa : x = a := Subtype.ext hx
    simpa only [hxa] using (SimpleGraph.Reachable.rfl : H.Reachable a a)
  by_cases hy : (x : V) = v
  · right
    have hxb : x = b := Subtype.ext hy
    simpa only [hxb] using (SimpleGraph.Reachable.rfl : H.Reachable b b)
  rcases hd (x : V) with h | h
  · left
    apply SimpleGraph.Adj.reachable
    change (eraseEdge G u v).Adj (x : V) u
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨h, ?_⟩
    intro hh
    rcases Sym2.eq_iff.mp hh with h₁ | h₁
    · exact hx h₁.1
    · exact hy h₁.1
  · right
    apply SimpleGraph.Adj.reachable
    change (eraseEdge G u v).Adj (x : V) v
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨h, ?_⟩
    intro hh
    rcases Sym2.eq_iff.mp hh with h₁ | h₁
    · exact hx h₁.1
    · exact hy h₁.1

/-- Exact all-t criterion, no sign restriction on t and no chosen optimal cut.
    The extra obligations are precisely the retained-endpoint separating sets. -/
theorem tough_erase_dominating_iff (G : SimpleGraph V) (u v : V)
    (he : G.Adj u v) (hd : Dominating G u v) (t : ℝ) :
    IsTough (eraseEdge G u v) t ↔
      IsTough G t ∧
      ∀ (S : Set V) (hu : u ∉ S) (hv : v ∉ S),
        ¬ ((eraseEdge G u v).induce Sᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩ →
        t * 2 ≤ S.ncard := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro S hS
      by_cases hu : u ∈ S
      · have hc := components_eq_of_lost G u v S (Or.inl hu)
        rw [← hc] at hS ⊢
        exact h S hS
      · by_cases hv : v ∈ S
        · have hc := components_eq_of_lost G u v S (Or.inr hv)
          rw [← hc] at hS ⊢
          exact h S hS
        · have hc := components_before G u v he hd S hu hv
          rw [hc] at hS
          exact False.elim ((Nat.lt_irrefl 1) hS)
    · intro S hu hv hn
      have hc := components_after G u v hd S hu hv
      rw [if_neg hn] at hc
      have hS : 1 < numComponents (eraseEdge G u v) S := by rw [hc]; decide
      simpa only [hc, Nat.cast_ofNat] using h S hS
  · rintro ⟨hG,hCut⟩ S hS
    by_cases hu : u ∈ S
    · have hc := components_eq_of_lost G u v S (Or.inl hu)
      rw [hc] at hS ⊢
      exact hG S hS
    · by_cases hv : v ∈ S
      · have hc := components_eq_of_lost G u v S (Or.inr hv)
        rw [hc] at hS ⊢
        exact hG S hS
      · have hc := components_after G u v hd S hu hv
        by_cases hr : ((eraseEdge G u v).induce Sᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩
        · rw [if_pos hr] at hc
          rw [hc] at hS
          exact False.elim ((Nat.lt_irrefl 1) hS)
        · rw [if_neg hr] at hc
          rw [hc, Nat.cast_ofNat]
          exact hCut S hu hv hr

end FCDominatingToughness
