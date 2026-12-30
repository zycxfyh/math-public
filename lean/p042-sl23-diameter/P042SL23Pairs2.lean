/- NEW UNCOMPILED candidate slice. Every row checks the native
matrix group using exact word-ball recurrence; no diagnostic table axiom. -/
import P042SL23Index
namespace SL23Research
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem pair_row12 : ∀ j : Fin 24, pairGood (enumerated 12) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row13 : ∀ j : Fin 24, pairGood (enumerated 13) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row14 : ∀ j : Fin 24, pairGood (enumerated 14) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row15 : ∀ j : Fin 24, pairGood (enumerated 15) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row16 : ∀ j : Fin 24, pairGood (enumerated 16) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row17 : ∀ j : Fin 24, pairGood (enumerated 17) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
#print axioms pair_row12
#print axioms pair_row13
#print axioms pair_row14
#print axioms pair_row15
#print axioms pair_row16
#print axioms pair_row17
end SL23Research

