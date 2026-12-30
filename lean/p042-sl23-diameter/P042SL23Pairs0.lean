/- NEW UNCOMPILED candidate slice. Every row checks the native
matrix group using exact word-ball recurrence; no diagnostic table axiom. -/
import P042SL23Index
namespace SL23Research
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem pair_row0 : ∀ j : Fin 24, pairGood (enumerated 0) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row1 : ∀ j : Fin 24, pairGood (enumerated 1) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row2 : ∀ j : Fin 24, pairGood (enumerated 2) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row3 : ∀ j : Fin 24, pairGood (enumerated 3) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row4 : ∀ j : Fin 24, pairGood (enumerated 4) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row5 : ∀ j : Fin 24, pairGood (enumerated 5) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
#print axioms pair_row0
#print axioms pair_row1
#print axioms pair_row2
#print axioms pair_row3
#print axioms pair_row4
#print axioms pair_row5
end SL23Research

