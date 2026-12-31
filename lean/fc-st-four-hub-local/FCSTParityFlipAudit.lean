import FCSTParityFlip
import FCSTParityStateAudit

namespace FCSTParity.FlipAudit
open FCSTParity FCSTParity.StateAudit

abbrev I := Incidence (Fin 4) (Fin 2)
def reused : I := (p,⟨some 0,1⟩)
def relabelled : I := (p,⟨some 1,2⟩)
def released : I := (p,⟨none,1⟩)
def closing : I := (p,⟨some 1,0⟩)

theorem fixture_valid : ValidState direct attach 0 1 p := by
  constructor
  · decide
  · decide
  · decide
  · simp [p,pre,Legs,attachmentLeg,direct,attach] <;> decide
  · decide

theorem reused_nonclosing : Nonclosing direct attach 0 1 reused :=
  ⟨fixture_valid,by decide,by decide⟩
theorem relabelled_nonclosing : Nonclosing direct attach 0 1 relabelled :=
  ⟨fixture_valid,by decide,by decide⟩
theorem released_nonclosing : Nonclosing direct attach 0 1 released :=
  ⟨fixture_valid,by decide,by decide⟩

theorem reused_result : stateFlip 0 reused =
    some ([(none,1),(some 0,3),(none,2)],⟨some 0,1⟩) := by decide
theorem relabelled_result : stateFlip 0 relabelled =
    some ([(none,1),(some 0,2),(some 1,3)],⟨none,2⟩) := by decide
theorem released_result : stateFlip 0 released =
    some ([(none,1),(none,3),(none,2)],⟨some 0,1⟩) := by decide
theorem released_hub : (0 : Fin 2) ∉ usedHubs (rotateIncidence 0 released).1 := by decide
theorem reused_twice : rotateIncidence 0 (rotateIncidence 0 reused) = reused := by decide
theorem relabelled_twice : rotateIncidence 0 (rotateIncidence 0 relabelled) = relabelled := by decide
theorem released_twice : rotateIncidence 0 (rotateIncidence 0 released) = released := by decide
theorem relabelled_not_fixed : rotateIncidence 0 relabelled ≠ relabelled := by decide
theorem closing_is_active : closing.2 ∈ activeMoves direct attach 0 closing.1 := by decide
theorem closing_not_nonclosing : ¬ Nonclosing direct attach 0 1 closing := by
  intro h
  exact h.2.2 rfl
theorem closing_breaks_seam :
    (rotateIncidence 0 closing).1.head? ≠ some (none,1) := by decide

/-- Use the actual general theorem on the fixture, not a surrogate
finite search for state rotations. -/
theorem reused_inverse_valid :
    Nonclosing direct attach 0 1 (rotateIncidence 0 reused) ∧
      rotateIncidence 0 (rotateIncidence 0 reused) = reused ∧
      rotateIncidence 0 reused ≠ reused ∧
      (rotateIncidence 0 reused).1.length = reused.1.length :=
  rotate_nonclosing direct attach 0 1 reused
    (fun _ _ h => Ne.symm h) (fun _ h => h rfl) reused_nonclosing

#print axioms FCSTParity.findPivot_of_split
#print axioms FCSTParity.vertex_source_split
#print axioms FCSTParity.old_source_tag_unique
#print axioms FCSTParity.fresh_pivot_label
#print axioms FCSTParity.old_tag_freed
#print axioms FCSTParity.flip_state_valid
#print axioms FCSTParity.active_last_split
#print axioms FCSTParity.inverse_raw
#print axioms FCSTParity.inverse_survives
#print axioms FCSTParity.flip_nonfixed
#print axioms FCSTParity.flip_known
#print axioms FCSTParity.flip_known_back
#print axioms FCSTParity.flip_known_length
#print axioms FCSTParity.nonclosing_flip
#print axioms FCSTParity.rotate_nonclosing
#print axioms reused_inverse_valid
#print axioms relabelled_not_fixed
#print axioms released_hub
#print axioms closing_breaks_seam
end FCSTParity.FlipAudit
