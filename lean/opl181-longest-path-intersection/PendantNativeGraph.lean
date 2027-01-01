import PendantCommon
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Init.Omega

namespace PendantExtension

variable {V A : Type*}

abbrev ExtVertex (V A : Type*) (t : Nat) := V ⊕ (A × Fin t)

def tagOwner (attach : A ↪ V) (t : Nat) (w : A × Fin t) : V := attach w.1
def tagDepth (t : Nat) (w : A × Fin t) : Nat := w.2.val

theorem tag_inj (attach : A ↪ V) (t : Nat) :
    ∀ u v : A × Fin t, tagOwner attach t u=tagOwner attach t v →
      tagDepth t u=tagDepth t v → u=v := by
  intro u v hu hv
  exact Prod.ext (attach.injective hu) (Fin.ext hv)

theorem tag_depth_lt (t : Nat) (w : A × Fin t) : tagDepth t w<t := w.2.isLt

/-- Exactly one t-edge pendant arm for each attachment label.
    No new tags exist when t=0. The embedding prevents duplicate arms
    at the same old vertex. -/
def nativeGraph (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) :
    SimpleGraph (ExtVertex V A t) where
  Adj := adj G.Adj (tagOwner attach t) (tagDepth t)
  symm := ⟨adj_symm G.Adj (tagOwner attach t) (tagDepth t)
    (fun _ _ h => h.symm)⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl v => exact G.irrefl
    | inr w =>
      intro h
      have he : tagOwner attach t w=tagOwner attach t w ∧
        (tagDepth t w=tagDepth t w+1 ∨ tagDepth t w=tagDepth t w+1) := h
      rcases he.2 with h|h <;> omega⟩

theorem old_adj_iff (G : SimpleGraph V) (attach : A ↪ V) (t : Nat) (u v : V) :
    (nativeGraph G attach t).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

theorem vertex_card [Fintype V] [Fintype A] (t : Nat) :
    Fintype.card (ExtVertex V A t)=Fintype.card V+Fintype.card A*t := by
  simp [ExtVertex]

/-- A genuine forward native graph consumer of the cap theorem:
    all simple support lists have the uniform upper bound. -/
theorem native_list_upper (G : SimpleGraph V) (attach : A ↪ V) (t L : Nat)
    (hL : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length-1≤L)
    (p : List (ExtVertex V A t)) (hn : p.Nodup)
    (hc : p.IsChain (nativeGraph G attach t).Adj) : p.length-1≤L+2*t :=
  uniform_upper G.Adj (tagOwner attach t) (tagDepth t) t L
    (tag_inj attach t) (tag_depth_lt t) hL p hn hc

end PendantExtension
