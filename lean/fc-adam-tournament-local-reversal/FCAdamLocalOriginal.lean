/- Uncompiled. FC literal reverseArc and permutation-set ncard consumer.
   FC original Apache-2.0 b6fe7d859c0423d83266ac31f855021101e0bb55.
   No claim of general tournament conjecture or new numerical census. -/
import FCAdamLocalCount
import Mathlib.Combinatorics.Digraph.Basic

namespace FCAdamLocal
open Equiv Equiv.Perm
variable {V : Type*} [DecidableEq V]

def reverseArc (G : Digraph V) (u v : V) : Digraph V where
  Adj x y := (G.Adj x y ∧ ¬ (x=u ∧ y=v)) ∨ (x=v ∧ y=u)

noncomputable def numDirectedCycles (G : Digraph V) : ℕ :=
  {p : Perm V | p.IsCycle ∧ ∀ x, p x≠x → G.Adj x (p x)}.ncard

def IsTournament (G : Digraph V) : Prop :=
  (∀ x, ¬ G.Adj x x) ∧ ∀ x y, x≠y → (G.Adj x y ↔ ¬ G.Adj y x)

theorem local_tournament [Fintype V] (G : Digraph V) (hG : IsTournament G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u)
    (hout : ∀ x, x≠u → x≠v → G.Adj u x → G.Adj v x)
    (hin : ∀ x, x≠u → x≠v → G.Adj x v → G.Adj x u) :
    numDirectedCycles (reverseArc G u v) < numDirectedCycles G := by
  have ha : ∀ x y, G.Adj x y → ¬ G.Adj y x := by
    intro x y h
    have hne : x≠y := by intro e; subst y; exact hG.1 x h
    exact (hG.2 x y hne).mp h
  exact local_oriented_reversal ha huv hvw hwu hout hin

-- Strictness witness cannot be dropped. A single oriented edge is a
-- transitive tournament; both the initial and reversed cycle counts are zero.
def oneEdge (a b : Fin 2) : Digraph (Fin 2) where
  Adj x y := x=a ∧ y=b

theorem oneEdge_zero {a b : Fin 2} (hne : a≠b) :
    numDirectedCycles (oneEdge a b)=0 := by
  unfold numDirectedCycles
  rw [Set.ncard_eq_zero,Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨x,hx,_⟩ := hp.1
  have he := hp.2 x hx
  change x=a ∧ p x=b at he
  obtain ⟨hxa,hab⟩ := he
  subst x
  have hb : p b≠b := fun h => hne (p.injective (hab.trans h.symm))
  have hf := hp.2 b hb
  change b=a ∧ p b=b at hf
  exact hne hf.1.symm

theorem oneEdge_reverse : reverseArc (oneEdge 0 1) 0 1 = oneEdge 1 0 := by
  ext x y
  simp [reverseArc,oneEdge]

theorem transitive_pair_equal :
    numDirectedCycles (reverseArc (oneEdge 0 1) 0 1) =
    numDirectedCycles (oneEdge 0 1) := by
  rw [oneEdge_reverse,oneEdge_zero (by decide : (1:Fin 2)≠0),
    oneEdge_zero (by decide : (0:Fin 2)≠1)]

end FCAdamLocal
