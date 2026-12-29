import P036F3PointwiseShortOriginal
namespace P036F3PointwiseShortAudit
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseShort
#check original_f3_plenary_at_most_sixteen
#check all_rows16
#check opposite_f_forces_cube
-- A cubic cannot be applied indiscriminately to all nine rows: T=A=0,
-- P(X)=X² gives P(T±A)=0, but the short K has nonzero value at zero.
theorem not_all_rows_short :
    ev (0:F) (Ppoly 0 0)=0 ∧ ev (0:F) Kshort≠0:=by decide
-- This is the chosen row's certificate length, NOT a plenary lower bound.
theorem chosen_degree_sixteen : (recurrenceCoeffs (rowL16 1 2)).length=17:=by decide
#print axioms original_f3_plenary_at_most_sixteen
#print axioms original_eps_one16
#print axioms all_rows16
#print axioms row_recurrence_shape16
#print axioms short_three_operators
#print axioms opposite_f_forces_cube
#print axioms kernel_short_both
#print axioms shortened_pair_div
#print axioms not_all_rows_short
#print axioms chosen_degree_sixteen
end P036F3PointwiseShortAudit
