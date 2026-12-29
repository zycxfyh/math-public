import P036F3SingleZeroOriginal
/- Fresh independent import; only the new selected P=X(X+1) row. -/
noncomputable section
namespace P036F3SingleZeroAudit
open Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3Irreducible

#check dropped_side
#check lift_dropped_old_kernel
#check single_zero_row_annihilation
#check original_single_zero_plus_twelve
#print axioms dropped_side
#print axioms lift_dropped_old_kernel
#print axioms single_zero_row_annihilation
#print axioms original_single_zero_plus_twelve

theorem exact_polynomial_shape:
    (recurrenceCoeffs single_zeroL).length=13 ∧
    (recurrenceCoeffs single_zeroL).getD 12 0=1:=by decide

/-- Keeping the nonzero-root factor is necessary for this side lemma:
    the point B=1 is a genuine control for the native polynomial equations. -/
theorem nonzero_root_control:
    (1:F)*(1-1)^4=0 ∧ (1:F)*ev (1:F) (rowFor 0 1).Q=0 ∧
    (1:F)*ev (1:F) [1]≠0:=by decide

#print axioms exact_polynomial_shape
#print axioms nonzero_root_control
#check exact_polynomial_shape
#check nonzero_root_control
end P036F3SingleZeroAudit
