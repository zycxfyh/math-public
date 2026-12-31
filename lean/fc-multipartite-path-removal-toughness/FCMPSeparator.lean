/- Uncompiled. Exact two-terminal vertex separators after removing an edge
   of a complete multipartite graph. Only original native graph operations. -/
import FCLovaszMultipartiteConnectivity
import FCDominatingToughness

namespace FCMPSeparator
open Finset SimpleGraph FCLovaszMultipartite FCDominatingToughness
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def cutU (c : V → I) (u v : V) : Finset V := (outside c (c u)).erase v

theorem mem_cutU {c : V → I} {u v w : V} :
    w ∈ cutU c u v ↔ w ≠ v ∧ c w ≠ c u := by
  simp [cutU,outside]

theorem alive_edge {c : V → I} {u v x y : V}
    (hxy : c x ≠ c y) (hx : x ≠ u ∧ x ≠ v) :
    (eraseEdge (partGraph c) u v).Adj x y := by
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hxy, ?_⟩
  intro he
  rcases Sym2.eq_iff.mp he with hh|hh
  · exact hx.1 hh.1
  · exact hx.2 hh.1

theorem no_edge_from_endpoint {c : V → I} {u v : V} (S : Set V)
    (hu : u ∉ S) (hc : (cutU c u v : Set V) ⊆ S) :
    ∀ x : ↥(Sᶜ : Set V), ¬ ((eraseEdge (partGraph c) u v).induce Sᶜ).Adj ⟨u,hu⟩ x := by
  intro x hx
  change (eraseEdge (partGraph c) u v).Adj u (x : V) at hx
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hx
  have hn : (x : V) ≠ v := fun h => hx.2 (Sym2.eq_iff.mpr (Or.inl ⟨rfl,h⟩))
  exact x.property (hc (mem_cutU.mpr ⟨hn,hx.1.symm⟩))

theorem erased_symm (G : SimpleGraph V) (u v : V) :
    eraseEdge G u v = eraseEdge G v u := by
  unfold eraseEdge
  rw [Sym2.eq_swap]

theorem isolated_reachable_eq {W : Type*} {H : SimpleGraph W} {a b : W}
    (h : ∀ x, ¬ H.Adj a x) (hr : H.Reachable a b) : a=b := by
  obtain ⟨P⟩ := hr
  cases P with
  | nil => rfl
  | cons e P => exact False.elim (h _ e)

theorem exact_separator (c : V → I) (u v : V) (h : c u ≠ c v)
    (S : Set V) (hu : u ∉ S) (hv : v ∉ S) :
    ¬ ((eraseEdge (partGraph c) u v).induce Sᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩ ↔
      (cutU c u v : Set V) ⊆ S ∨ (cutU c v u : Set V) ⊆ S := by
  classical
  constructor
  · intro hn
    by_contra hh
    have hU : ¬ (cutU c u v : Set V) ⊆ S := fun q => hh (Or.inl q)
    have hV : ¬ (cutU c v u : Set V) ⊆ S := fun q => hh (Or.inr q)
    obtain ⟨a,ha,haS⟩ : ∃ a : V, a ∈ cutU c u v ∧ a ∉ S := by
      by_contra ha
      apply hU
      intro a ha'
      by_contra hS
      exact ha ⟨a,ha',hS⟩
    obtain ⟨b,hb,hbS⟩ : ∃ b : V, b ∈ cutU c v u ∧ b ∉ S := by
      by_contra hb
      apply hV
      intro b hb'
      by_contra hS
      exact hb ⟨b,hb',hS⟩
    let H := (eraseEdge (partGraph c) u v).induce Sᶜ
    let U : ↥(Sᶜ : Set V) := ⟨u,hu⟩
    let W : ↥(Sᶜ : Set V) := ⟨v,hv⟩
    let A : ↥(Sᶜ : Set V) := ⟨a,haS⟩
    let B : ↥(Sᶜ : Set V) := ⟨b,hbS⟩
    have ha' := mem_cutU.mp ha
    have hb' := mem_cutU.mp hb
    have hax : a ≠ u ∧ a ≠ v := ⟨fun q => ha'.2 (congrArg c q),ha'.1⟩
    have hbx : b ≠ u ∧ b ≠ v := ⟨hb'.1,fun q => hb'.2 (congrArg c q)⟩
    have eAU : H.Adj A U := alive_edge ha'.2 hax
    have eBW : H.Adj B W := alive_edge hb'.2 hbx
    apply hn
    change H.Reachable U W
    by_cases hav : c a = c v
    · by_cases hbu : c b = c u
      · have eAB : H.Adj A B :=
          alive_edge (fun q => ha'.2 (q.trans hbu)) hax
        exact eAU.symm.reachable.trans (eAB.reachable.trans eBW.reachable)
      · have eBU : H.Adj B U := alive_edge hbu hbx
        exact eBU.symm.reachable.trans eBW.reachable
    · have eAW : H.Adj A W := alive_edge hav hax
      exact eAU.symm.reachable.trans eAW.reachable
  · intro hc hr
    have huv : u ≠ v := fun q => h (congrArg c q)
    rcases hc with hc|hc
    · exact huv (congrArg Subtype.val
        (isolated_reachable_eq (no_edge_from_endpoint S hu hc) hr))
    · rw [erased_symm (partGraph c) u v] at hr
      exact huv (congrArg Subtype.val
        (isolated_reachable_eq (no_edge_from_endpoint S hv hc) hr.symm)).symm

theorem cutU_card (c : V → I) (u v : V) (h : c u ≠ c v) :
    (cutU c u v).card = (outside c (c u)).card - 1 := by
  unfold cutU
  apply card_erase_of_mem
  simp [outside,h.symm]

theorem cutU_retains (c : V → I) (u v : V) :
    u ∉ (cutU c u v : Set V) ∧ v ∉ (cutU c u v : Set V) := by
  simp [cutU,outside]

end FCMPSeparator
