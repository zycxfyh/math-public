/- NEW UNCOMPILED candidate slice. Every row checks the native
matrix group using exact word-ball recurrence; no diagnostic table axiom. -/
import P042SL23Index
namespace SL23Research
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem pair_row6 : ∀ j : Fin 24, pairGood (enumerated 6) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row7 : ∀ j : Fin 24, pairGood (enumerated 7) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row8 : ∀ j : Fin 24, pairGood (enumerated 8) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row9 : ∀ j : Fin 24, pairGood (enumerated 9) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row10 : ∀ j : Fin 24, pairGood (enumerated 10) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row11 : ∀ j : Fin 24, pairGood (enumerated 11) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
#print axioms pair_row6
#print axioms pair_row7
#print axioms pair_row8
#print axioms pair_row9
#print axioms pair_row10
#print axioms pair_row11
end SL23Research

