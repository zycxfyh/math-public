import P036F3PointwiseNilOriginal
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseShort P036F3PointwiseNil
#check actual_A4
#check nil_side_transport
#check drop_zero_factor
#check all_rows14
#check row_recurrence_shape14
#check original_f3_plenary_at_most_fourteen
#print axioms actual_A4
#print axioms nil_side_transport
#print axioms drop_zero_factor
#print axioms all_rows14
#print axioms row_recurrence_shape14
#print axioms original_f3_plenary_at_most_fourteen
-- The removed factor really matters without the nil transport hypothesis.
example : ev (0:F) [0,1,1,1]=0 ∧ ev (0:F) [1,1,1]≠0 := by decide
example : (0:F)*(0-1)^4=0 := by decide
example : (recurrenceCoeffs (rowL14 2 0)).length=15 := by decide
#print axioms row_recurrence_shape14
