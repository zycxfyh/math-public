/- NEW UNCOMPILED candidate slice. Every row checks the native
matrix group using exact word-ball recurrence; no diagnostic table axiom. -/
import P042SL23Index
namespace SL23Research
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem pair_row18 : ∀ j : Fin 24, pairGood (enumerated 18) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row19 : ∀ j : Fin 24, pairGood (enumerated 19) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row20 : ∀ j : Fin 24, pairGood (enumerated 20) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row21 : ∀ j : Fin 24, pairGood (enumerated 21) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row22 : ∀ j : Fin 24, pairGood (enumerated 22) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
theorem pair_row23 : ∀ j : Fin 24, pairGood (enumerated 23) (enumerated j) := by
  intro j
  apply pairGoodIdx_sound
  fin_cases j <;> decide +kernel
#print axioms pair_row18
#print axioms pair_row19
#print axioms pair_row20
#print axioms pair_row21
#print axioms pair_row22
#print axioms pair_row23
end SL23Research

