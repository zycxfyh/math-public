import P113TernaryUpper

open P113Ternary
open P113Ternary.Letter

#check occ_native
#check sym_native_iff
#check t10_sym
#check t15_sym
#check observed_blocks
#check small14
#check small15
#check native_observation_even
#print axioms occ_native
#print axioms sym_native_iff
#print axioms sym_padLeft
#print axioms sym_padRight
#print axioms t10_sym
#print axioms t15_sym
#print axioms observed_blocks
#print axioms four_period
#print axioms small14
#print axioms small15
#print axioms normalized_observation_even
#print axioms native_observation_even

example : occ [x,o] t15=9 := by decide
example : occ [y,o] t15=9 := by decide
example : occ [x,o] [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x]=9 := by decide
example : occ [y,o] [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x]=8 := by decide

example : ¬ Sym 3 [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x] := by
  intro h
  have h' := h [x,o] (by decide)
  exact (by decide : occ [x,o] [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x] ≠
    occ (flip [x,o]) [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x]) h'
