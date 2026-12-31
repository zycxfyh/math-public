import FCSTParityOptions

namespace FCSTParity.StateAudit
open FCSTParity

abbrev direct (a b : Fin 4) : Prop := a ≠ b
abbrev attach (_ : Fin 2) (_ : Fin 4) : Prop := True
def pre : List (Option (Fin 2) × Fin 4) := [(none,1),(some 0,2)]
def p : List (Option (Fin 2) × Fin 4) := pre ++ [(none,3)]
def opts : Finset (Move (Fin 4) (Fin 2)) := rawMoves direct attach 0 p
def survive : Finset (Move (Fin 4) (Fin 2)) := survivingMoves direct attach 0 pre none 3

theorem used_earlier : (1 : Fin 4) ∈ earlier 0 p 0 := by decide
theorem used_not_later : (2 : Fin 4) ∉ earlier 0 p 0 := by decide
theorem actual_backtrack : (⟨none,2⟩ : Move (Fin 4) (Fin 2)) ∈ opts := by decide
theorem actual_erased : (⟨none,2⟩ : Move (Fin 4) (Fin 2)) ∉ survive := by decide
theorem different_tag_survives : (⟨some 1,2⟩ : Move (Fin 4) (Fin 2)) ∈ survive := by decide
theorem exact_counts : opts.card = 7 ∧ survive.card = 6 := by decide

theorem unchanged_last_step :
    rotateSuffix (none : Option (Fin 2)) (3 : Fin 4) [] = [(none,3)] := by decide

#print axioms FCSTParity.rev_mem_split
#print axioms FCSTParity.earlier_nonempty_iff
#print axioms FCSTParity.earlier_card_le_one
#print axioms FCSTParity.raw_move_actual_leg
#print axioms FCSTParity.raw_moves_odd
#print axioms FCSTParity.last_backtrack_mem
#print axioms FCSTParity.surviving_moves_even
#print axioms different_tag_survives
#print axioms exact_counts
end FCSTParity.StateAudit
