/-
Finite witness for the DeVos rainbow-cycle question, based on the six-vertex
orientation of Galeana-Sánchez and Rojas-Monroy (2004), DOI 10.1016/j.disc.2003.11.015,
as transcribed in Formal Conjectures. Recolour one arc after renaming colours.
The three predicates below expand the exact FC source semantics; attribution:
Copyright 2026 The Formal Conjectures Authors (Apache License 2.0).
UNCOMPILED, initial target Lean 4.35 / Mathlib 56a0058.
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

namespace FCDeVos

-- Literal expansion of Digraph.IsTournament in FC's Tournament.lean.
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

-- Literal expansion of SandsSauerWoodrow.MonoReachable.
def MonoReachable {V C : Type*} (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w

-- Literal existential excluded by the original DeVos question.
def HasRainbowCycle {V C : Type*} (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
    (∀ i, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i ↦ c (p i) (p (i+1)))

abbrev V := Fin 6
abbrev C := Fin 4

def arcColor (a b : V) : Option C :=
  match a.val,b.val with
  | 0,1 => some 0
  | 0,2 => some 2
  | 1,2 => some 3
  | 1,3 => some 1
  | 1,4 => some 0
  | 2,3 => some 2
  | 2,4 => some 1
  | 2,5 => some 0
  | 3,0 => some 0
  | 3,4 => some 0
  | 3,5 => some 1
  | 4,0 => some 1
  | 4,5 => some 3
  | 5,0 => some 2
  | 5,1 => some 3
  | _,_ => none

def G : Digraph V := ⟨fun a b => arcColor a b ≠ none⟩
def col (a b : V) : C := (arcColor a b).getD 0

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (arcColor a b ≠ none))

theorem tournament : IsTournament G := by
  unfold IsTournament
  decide +kernel

theorem uses_every_colour : ∀ c : C, ∃ a b : V, G.Adj a b ∧ col a b = c := by
  unfold col
  decide +kernel

-- Restores the older FC colour on the single changed arc, after relabelling colors 1 and 3.
def mutantCol (a b : V) : C :=
  if a=2 ∧ b=5 then 1 else col a b

def mutantCycle (i : Fin 4) : V :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 5

end FCDeVos
