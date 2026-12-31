/- Uncompiled. Exact native vertex connectivity for a finite complete multipartite graph.
   IsKConnected definition adapted from FC Connectivity.lean b6fe7d... Apache-2.0. -/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

namespace FCLovaszMultipartite
open Finset SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def partGraph (c : V → I) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

def outside (c : V → I) (i : I) : Finset V := univ.filter fun v => c v ≠ i

theorem rem_card (S : Finset V) :
    Fintype.card (↥((S : Set V)ᶜ)) = Fintype.card V - S.card := by
  rw [Fintype.card_compl_set]
  simp

theorem exists_rem_of_card_lt (S : Finset V) (h : S.card < Fintype.card V) :
    ∃ x : V, x ∉ S := by
  by_contra hn
  have hS : (univ : Finset V) ⊆ S := by
    intro x hx
    by_contra hnot
    exact hn ⟨x,hnot⟩
  have := card_le_card hS
  rw [card_univ] at this
  omega

theorem exists_outside_rem (c : V → I) (i : I) (S : Finset V)
    (h : S.card < (outside c i).card) :
    ∃ x : V, x ∉ S ∧ c x ≠ i := by
  by_contra hn
  have hsub : outside c i ⊆ S := by
    intro x hx
    by_contra hnot
    exact hn ⟨x,hnot,(mem_filter.mp hx).2⟩
  exact (not_le_of_gt h) (card_le_card hsub)

theorem part_connected_after {c : V → I} {k : ℕ}
    (hn : k < Fintype.card V)
    (hout : ∀ i, k ≤ (outside c i).card)
    (S : Finset V) (hs : S.card < k) :
    ((partGraph c).induce ((S : Set V)ᶜ)).Connected := by
  obtain ⟨x,hx⟩ := exists_rem_of_card_lt S (hs.trans hn)
  letI : Nonempty (↥((S : Set V)ᶜ)) := ⟨⟨x,hx⟩⟩
  refine ⟨?_⟩
  intro a b
  by_cases he : c a.val = c b.val
  · obtain ⟨z,hz,hcz⟩ := exists_outside_rem c (c a.val) S (hs.trans_le (hout _))
    let w : ↥((S : Set V)ᶜ) := ⟨z,hz⟩
    have h1 : ((partGraph c).induce ((S : Set V)ᶜ)).Adj a w := hcz.symm
    have h2 : ((partGraph c).induce ((S : Set V)ᶜ)).Adj w b :=
      fun e => hcz (e.trans he.symm)
    exact h1.reachable.trans h2.reachable
  · exact (show ((partGraph c).induce ((S : Set V)ᶜ)).Adj a b from he).reachable

theorem outside_enough {c : V → I} {k : ℕ} (h : IsKConnected (partGraph c) k)
    (i : I) : k ≤ (outside c i).card := by
  by_contra hn
  have hs : (outside c i).card < k := Nat.lt_of_not_ge hn
  let S := outside c i
  let T := (S : Set V)ᶜ
  have ha : ∀ x : T, c x.val=i := by
    intro x
    by_contra hx
    exact x.property (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have hbot : (partGraph c).induce T = ⊥ := by
    ext a b
    change c a.val ≠ c b.val ↔ False
    simp [ha a,ha b]
  have hconn := h.2 S hs
  change ((partGraph c).induce T).Connected at hconn
  rw [hbot,connected_bot_iff] at hconn
  haveI : Subsingleton T := hconn.1
  have hcard : Fintype.card T ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hrem : Fintype.card T = Fintype.card V - S.card := rem_card S
  have hh := h.1
  change S.card < k at hs
  omega

theorem exact_multipartite_connected (c : V → I) (k : ℕ) :
    IsKConnected (partGraph c) k ↔
      k < Fintype.card V ∧ ∀ i, k ≤ (outside c i).card := by
  constructor
  · intro h
    exact ⟨h.1,outside_enough h⟩
  · rintro ⟨hn,hout⟩
    exact ⟨hn,part_connected_after hn hout⟩

-- The induced graph is again complete multipartite, with labels restricted.
theorem induce_partGraph (c : V → I) (D : Finset V) :
    (partGraph c).induce ((D : Set V)ᶜ) =
      partGraph (fun v : ↥((D : Set V)ᶜ) => c v.val) := by
  rfl

theorem exact_after_removal (c : V → I) (D : Finset V) (k : ℕ) :
    IsKConnected ((partGraph c).induce ((D : Set V)ᶜ)) k ↔
      k < Fintype.card (↥((D : Set V)ᶜ)) ∧
      ∀ i, k ≤ (outside (fun v : ↥((D : Set V)ᶜ) => c v.val) i).card := by
  rw [induce_partGraph,exact_multipartite_connected]

end FCLovaszMultipartite
