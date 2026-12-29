import HLHalfInverseMetric
open HLHalf
#check encodeNat_decodeNat
#check decodeNat_encodeNat
#check encodeNat_eq_iff_rows
#check fixed_length_surj
#check one_dist_exact
#check n1_actual_two_bounds
#check one_forward_sharp
#check one_reverse_sharp
#check original_no_uniform_Lipschitz
#check old_counter_distance
#check no_uniform_inverse_Lipschitz
#check inverse_input_distance
#check inverse_code_distance
#print axioms step_right
#print axioms step_left
#print axioms encodeNat_decodeNat
#print axioms decodeNat_encodeNat
#print axioms encodeNat_eq_iff_rows
#print axioms fixed_length_surj
#print axioms one_dist_exact
#print axioms one_forward
#print axioms one_reverse
#print axioms n1_actual_two_bounds
#print axioms one_forward_sharp
#print axioms one_reverse_sharp
#print axioms original_no_uniform_Lipschitz
#print axioms old_counter_distance
#print axioms inverse_input_distance
#print axioms inverse_code_distance
#print axioms no_uniform_inverse_Lipschitz
#print axioms sample_early_switch
-- Independent literal controls, including negative sign and a zero column.
example : encodeNat [(0,0),(-3,3),(0,0),(-3,3)] = [(0,0),(0,3),(0,0),(0,6)] := by decide
example : natOutDist (encodeNat (Ainv 2 5)) (encodeNat (Binv 2 5))=1 := by decide
