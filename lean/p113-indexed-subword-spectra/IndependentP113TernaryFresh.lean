import P113TernaryAudit
open P113Ternary P113Ternary.Letter
#check native_observation_even
#check t10_sym
#check t15_sym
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
example : Sym 3 t10 := t10_sym
example : Sym 3 t15 := t15_sym
example : occ [x,o] t15=9 := by decide
example : occ [y,o] t15=9 := by decide
example : occ [y,o] [y,x,o,y,x,x,x,o,y,y,y,o,x,y,x]=8 := by decide
