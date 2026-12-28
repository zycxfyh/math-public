import UlamLCS
namespace UlamFive
set_option maxRecDepth 10000

theorem control_adjacent_not_independent :
    ck adjacent cylinders [] [0,1] (.color [[0,1]]) = false := by decide
theorem control_missing_coverage :
    ck adjacent cylinders [] [0] (.color []) = false := by decide
theorem control_invalid_cylinder :
    ck adjacent cylinders [0] [] (.cyl 100) = false := by decide
theorem control_empty_coloring :
    ck adjacent cylinders [] [] (.color []) = true := by decide

#check original_nonlifted_upper
#check original_nonlifted_maximum
#check original_five_bound
#print axioms group_bound
#print axioms ck_sound
#print axioms branch_goal
#print axioms perm_inj
#print axioms perm_surj
#print axioms adj_exact
#print axioms root_verified
#print axioms original_five_bound
#print axioms witness_not_cyl
#print axioms ballMismatch_correct
#print axioms original_five_witness
#print axioms lcs_symbols
#print axioms near2_lcs
#print axioms near1_lcs
#print axioms original_nonlifted_upper
#print axioms original_nonlifted_maximum
#print axioms control_adjacent_not_independent
#print axioms control_missing_coverage
#print axioms control_invalid_cylinder
#print axioms control_empty_coloring
end UlamFive

