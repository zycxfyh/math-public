import FCSTParityDetour

namespace FCSTParity.HubAudit
open FCSTParity

abbrev direct (a b : Fin 3) : Prop := a ≠ b
abbrev attach (_ : Fin 1) (a : Fin 3) : Prop := a ≠ 1
abbrev attachAll (_ : Fin 1) (_ : Fin 3) : Prop := True

def old : List (Option (Fin 1) × Fin 3) := [(none,1),(none,2)]
def reused : List (Option (Fin 1) × Fin 3) := [(none,1),(some 0,2)]

abbrev fixtureAdj : (Fin 3 ⊕ Fin 1) → (Fin 3 ⊕ Fin 1) → Prop
  | .inl a,.inl b => a ≠ b ∧ ¬ IsSeam 0 1 a b
  | .inl a,.inr t => attach t a
  | .inr t,.inl a => attach t a
  | .inr _,.inr _ => False

instance : DecidableRel fixtureAdj := fun a b => by
  cases a <;> cases b <;> exact inferInstance

def graph : SimpleGraph (Fin 3 ⊕ Fin 1) where
  Adj := fixtureAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel fixtureAdj)

theorem old_valid : ValidState direct attach 0 1 old := by
  constructor
  · decide
  · decide
  · decide
  · simp [old,Legs,attachmentLeg] <;> decide
  · decide

theorem old_hub_free : usedHubs old = [] := by decide
theorem direct_degree : ∀ z : Fin 3, (directChoices direct z).card = 2 := by decide
theorem actual_parity : (∀ t : Fin 1, (neighbors attach t).card % 2 = 0) ∧
    (∀ z : Fin 3, z ≠ 0 → z ≠ 1 →
      ((directChoices direct z).card + (adjacentHubs attach z).card) % 2 = 1) := by decide

theorem closing_hub_real :
    (⟨some 0,0⟩ : Move (Fin 3) (Fin 1)) ∈ activeMoves direct attach 0 old := by decide

theorem used_hub_cannot_close :
    (⟨some 0,0⟩ : Move (Fin 3) (Fin 1)) ∉ activeMoves direct attachAll 0 reused := by decide

theorem expansion_fixture :
    expandTail (old.tail ++ [(some 0,0)]) =
       ([.inl 2,.inr 0,.inl 0] : List (Fin 3 ⊕ Fin 1)) := by decide

theorem actual_fixture_detour :
    ∃ Q : graph.Walk (.inl 1) (.inl 0), Q.IsPath ∧ 2 < Q.length ∧
      (∀ a : Fin 3, Sum.inl a ∈ Q.support) ∧ (∃ t : Fin 1, Sum.inr t ∈ Q.support) := by
  exact parity_native_detour graph id direct attach 0 1 old (by decide)
    (fun _ _ h => Ne.symm h) (fun _ h => h rfl)
    (by decide) actual_parity.1 actual_parity.2 old_valid old_hub_free (by decide)
    (show ∀ a b : Fin 3, direct a b → fixtureAdj (.inl a) (.inl b) ∨ IsSeam 0 1 a b from by decide)
    (show ∀ t : Fin 1, ∀ a : Fin 3, attach t a → fixtureAdj (.inl a) (.inr t) from by decide)
    (fun _ _ h => h)

#print axioms FCSTParity.direct_next_unique
#print axioms FCSTParity.direct_tail_unique
#print axioms FCSTParity.hub_free_state_unique
#print axioms FCSTParity.closing_hub_fresh
#print axioms FCSTParity.second_closing_uses_hub
#print axioms FCSTParity.expand_nodup
#print axioms FCSTParity.expand_length
#print axioms FCSTParity.expanded_actual_chain
#print axioms FCSTParity.closing_steps
#print axioms FCSTParity.hub_closure_native_path
#print axioms FCSTParity.parity_native_detour
#print axioms actual_fixture_detour
#print axioms expansion_fixture
#print axioms used_hub_cannot_close
end FCSTParity.HubAudit
