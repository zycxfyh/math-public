import IARSchurEditTerminal

namespace SchurEdit
/-- Independent fresh literal consumer of the exact compiled theorem. -/
theorem fresh_literal_edit47 (g : Nat → Fin 6)
    (h : ∀ a b : Nat, 0 < a → 0 < b → a+b ≤ 546 →
      ¬ (g a = g b ∧ g b = g (a+b))) :
    47 ≤ ((List.range' 1 545).filter (fun x => decide (g x ≠ eseOld x))).length :=
  ese545_edit_lower47 g h

theorem fresh_near_excluded (g : Coloring)
    (hNear : (changed 545 eseOld g).length < 47) :
    ¬ SchurFree 546 g := fun h =>
  (Nat.not_lt_of_ge (ese545_edit_lower47 g h)) hNear

#check fresh_literal_edit47
#check fresh_near_excluded
#print axioms fresh_literal_edit47
#print axioms fresh_near_excluded
#print axioms ese545_edit_lower47
#print axioms ese545_edit_lower47_relabel
#print axioms disjoint_hits
#print axioms block_hits
#print axioms pack_sound
#print axioms case_exists
#print axioms color_case_bound
#print axioms seed_size
#print axioms goodC0Part0
#print axioms goodC0
#print axioms goodC1Part0
#print axioms goodC1
#print axioms goodC2APart0
#print axioms goodC2APart1
#print axioms goodC2APart2
#print axioms goodC2APart3
#print axioms goodC2APart4
#print axioms goodC2A
#print axioms goodC2BPart0
#print axioms goodC2BPart1
#print axioms goodC2BPart2
#print axioms goodC2BPart3
#print axioms goodC2BPart4
#print axioms goodC2B
#print axioms goodC3Part0
#print axioms goodC3
#print axioms goodC4APart0
#print axioms goodC4APart1
#print axioms goodC4APart2
#print axioms goodC4APart3
#print axioms goodC4APart4
#print axioms goodC4A
#print axioms goodC4BPart0
#print axioms goodC4BPart1
#print axioms goodC4BPart2
#print axioms goodC4BPart3
#print axioms goodC4BPart4
#print axioms goodC4B
#print axioms goodC5Part0
#print axioms goodC5
#print axioms cover0
#print axioms selectedGood0
#print axioms terminalGood0
#print axioms bound0
#print axioms cover1
#print axioms selectedGood1
#print axioms terminalGood1
#print axioms bound1
#print axioms cover2
#print axioms selectedGood2
#print axioms terminalGood2
#print axioms bound2
#print axioms cover3
#print axioms selectedGood3
#print axioms terminalGood3
#print axioms bound3
#print axioms cover4
#print axioms selectedGood4
#print axioms terminalGood4
#print axioms bound4
#print axioms cover5
#print axioms selectedGood5
#print axioms terminalGood5
#print axioms bound5
end SchurEdit
