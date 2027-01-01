import FCWOW40BridgeGain
import FCWOW40BridgeFiberStandaloneAudit

namespace FCWOW40BridgeGainAudit
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40LocalShore FCWOW40BridgeGain
open FCWOW40BridgeFiberStandaloneAudit
open scoped BigOperators

def evenShore : Finset (Fin 4) := {0,2}
def oddShore : Finset (Fin 4) := {1,3}

theorem c4_even_independent : IndependentOn fixtureC4 evenShore := by
  unfold IndependentOn
  decide

theorem c4_odd_independent : IndependentOn fixtureC4 oddShore := by
  unfold IndependentOn
  decide

theorem c4_first_guard : CycleGuardOn fixtureC4 (evenShore ∪ oddShore) 1 := by
  intro v p hp _
  have hh := hp.three_le_length
  omega

/-- Use the previously accepted real C4, not a new graph enumeration.
    The numerical theorem itself now produces an actual 3-vertex forest. -/
theorem c4_retained_three :
    ∃ R : Finset (Fin 4), AcyclicLiteral (fixtureC4.induce (R : Set (Fin 4))) ∧
      R.card = 3 := by
  let A : Fin 1 → Finset (Fin 4) := fun _ => evenShore
  let B : Fin 1 → Finset (Fin 4) := fun _ => oddShore
  have hl : ∀ i z, z ∈ A i ∪ B i → (0 : Fin 1) = i :=
    fun i _ _ => Subsingleton.elim _ _
  have hd : ∀ i, Disjoint (A i) (B i) := by
    intro i
    change Disjoint evenShore oddShore
    decide
  have hs : ∀ i, (A i).card ≤ (B i).card := by
    intro i
    change evenShore.card ≤ oddShore.card
    decide
  have hc : ∀ a b : Fin 4, s(a,b) ∈ fixtureC4.edgeSet →
      (0 : Fin 1) ≠ 0 → fixtureC4.IsBridge s(a,b) :=
    fun _ _ _ hn => (hn rfl).elim
  obtain ⟨R,_,hf,hr,_,_⟩ :=
    exists_retained_forest fixtureC4 (fun _ => (0 : Fin 1)) A B (fun _ => 1)
      hl hd (fun _ => c4_even_independent) (fun _ => c4_odd_independent)
      hs (fun _ => c4_first_guard) hc
  refine ⟨R,hf,?_⟩
  have he : (∑ i : Fin 1, ((B i).card+min (A i).card 1)) = 3 := by decide
  exact hr.trans he

/-- Exact guard is essential on the actual previously accepted C4 cycle. -/
theorem c4_not_second_guard : ¬ CycleGuardOn fixtureC4 (evenShore ∪ oddShore) 2 := by
  intro h
  have hs : ∀ z ∈ fixtureCycle.support, z ∈ evenShore ∪ oddShore := by decide
  exact (show ¬ 2*2 < fixtureCycle.length by decide) (h fixtureCycle fixtureCycle_isCycle hs)

example : gain 0 1 0 = 1 := by decide
example : gain 3 3 2 = 4 := by decide
example : gain 2 2 1 = 2 := by decide

end FCWOW40BridgeGainAudit

#print axioms FCWOW40LocalShore.cycleGuard_iff_induced
#print axioms FCWOW40LocalShore.alternating_balance
#print axioms FCWOW40LocalShore.small_shore_acyclic
#print axioms FCWOW40BridgeGain.gain_exact
#print axioms FCWOW40BridgeGain.gain_coarse
#print axioms FCWOW40BridgeGain.labeled_card
#print axioms FCWOW40BridgeGain.selected_fiber_eq
#print axioms FCWOW40BridgeGain.exists_retained_forest
#print axioms FCWOW40BridgeGainAudit.c4_retained_three
#print axioms FCWOW40BridgeGainAudit.c4_not_second_guard
