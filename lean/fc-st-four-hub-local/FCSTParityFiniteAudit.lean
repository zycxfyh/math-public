import FCSTParityFiniteCount
import FCSTParityFlipAudit

namespace FCSTParity.FiniteAudit
open FCSTParity FCSTParity.StateAudit FCSTParity.FlipAudit

abbrev C := CarrierIncidence (Fin 4) (Fin 2) 3
def old : C := ⟨⟨p,rfl⟩,⟨none,0⟩⟩
def other : C := ⟨⟨p,rfl⟩,⟨some 1,0⟩⟩
def reusedCarrier : C := ⟨⟨p,rfl⟩,⟨some 0,1⟩⟩

theorem old_mem : old ∈ finiteOptions direct attach 0 1 3 :=
  (mem_finite_options direct attach 0 1 old).mpr ⟨fixture_valid,by decide⟩
theorem other_mem : other ∈ finiteOptions direct attach 0 1 3 :=
  (mem_finite_options direct attach 0 1 other).mpr ⟨fixture_valid,by decide⟩
theorem same_state_two_labels : old.1 = other.1 ∧ isClosing 0 old ∧
    isClosing 0 other ∧ other ≠ old := by decide

theorem reused_carrier_roundtrip :
    finiteRotate 0 (finiteRotate 0 reusedCarrier) = reusedCarrier := by decide
theorem reused_carrier_nonfixed : finiteRotate 0 reusedCarrier ≠ reusedCarrier := by decide

theorem fixture_second_closing :
    ∃ j ∈ finiteOptions direct attach 0 1 3, isClosing 0 j ∧ j ≠ old :=
  finite_second_closing direct attach 0 1 3 (by decide)
    (fun _ _ h => Ne.symm h) (fun _ h => h rfl) (by decide) (by decide) old old_mem (by decide)

/-- With an even rather than odd total endpoint degree, the parity
conclusion is genuinely false, even for the same valid labelled path. -/
abbrev cycle (a b : Fin 4) : Prop := a.val % 2 ≠ b.val % 2

theorem fixture_direct_adapter :
    ∃ j : Incidence (Fin 4) (Fin 2), ValidState direct attach 0 1 j.1 ∧
      j.2 ∈ activeMoves direct attach 0 j.1 ∧ j.2.2 = 0 ∧
      j ≠ (p,⟨none,0⟩) ∧ j.1.length = p.length :=
  second_closing_from_direct direct attach 0 1 p (by decide)
    (fun _ _ h => Ne.symm h) (fun _ h => h rfl)
    (by decide) (by decide) fixture_valid (by decide)

theorem fixture_cycle_valid : ValidState cycle attach 0 1 p := by
  constructor
  · decide
  · decide
  · decide
  · simp [p,pre,Legs,attachmentLeg,cycle,attach] <;> decide
  · decide

theorem fixture_cycle_internal_even :
    ∀ z : Fin 4, z ≠ 0 → z ≠ 1 →
      ((directChoices cycle z).card + (adjacentHubs attach z).card) % 2 = 0 := by decide

theorem fixture_even_degree_wrong :
    (activeMoves cycle attach 0 p).card % 2 = 1 := by decide

#print axioms FCSTParity.decode_incidence_injective
#print axioms FCSTParity.finite_rotate_decode
#print axioms FCSTParity.finite_rotate_nonclosing
#print axioms FCSTParity.endpoint_internal
#print axioms FCSTParity.active_valid_even
#print axioms FCSTParity.mem_nonclosing_options
#print axioms FCSTParity.finite_options_even
#print axioms FCSTParity.finite_closing_even
#print axioms FCSTParity.finite_second_closing
#print axioms FCSTParity.direct_closing_active
#print axioms FCSTParity.second_closing_from_direct
#print axioms FCSTParity.list_second_closing
#print axioms fixture_second_closing
#print axioms same_state_two_labels
#print axioms fixture_even_degree_wrong
end FCSTParity.FiniteAudit
