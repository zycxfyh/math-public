import P036F3ZeroQuadratic
/- Independent consumer import of the four new selected P rows. -/
noncomputable section
namespace P036F3FourRowsAudit
open Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3Irreducible

#check irr_kernel_nil
#check irr_kernel_small
#check lift_with_custom_kernel
#check irreducible_rows
#check recurrence_shape
#check chosen_cubic_chart
#check original_irreducible_rows_eight
#check zero_kernel_small
#check zero_row_annihilation
#check original_zero_quadratic_eight

#print axioms irr_kernel_nil
#print axioms irr_kernel_small
#print axioms lift_with_custom_kernel
#print axioms irreducible_rows
#print axioms recurrence_shape
#print axioms chosen_cubic_chart
#print axioms original_irreducible_rows_eight
#print axioms zero_kernel_small
#print axioms zero_row_annihilation
#print axioms original_zero_quadratic_eight

theorem four_rows_eight {V:Type*}[AddCommGroup V][Module F V]
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    (h:Conditions m ω e n S)(p0 p1:F)
    (hcase:IsIrrRow p0 p1∨(p0=0∧p1=0))
    (hrow:ChosenPrincipalCubic m ω (p1-1) (p0-p1) (-p0))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 8:=by
  rcases hcase with hI|⟨h0,h1⟩
  · exact original_irreducible_rows_eight m ω e n S h p0 p1 hI hrow hIdem
  · subst p0;subst p1
    exact original_zero_quadratic_eight m ω e n S h (by simpa using hrow) hIdem
#print axioms four_rows_eight
#check four_rows_eight
end P036F3FourRowsAudit
