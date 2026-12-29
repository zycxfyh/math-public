import P036F3SplitSmallDimOriginal
import P036F3SplitFullAudit
import P036F3SplitDimAudit
/- Independent consumer candidate, exact selected-row witness reused;
   do not recompile old witness modules. -/
noncomputable section
namespace P036F3SplitSmallDimAudit
open Module Q0Native P036F3PointwiseCert P036F3Irreducible
open P036F3SplitSmallDim
#check nil_shrink
#check high_nil_range_le_one
#check quotient_square_to_zero
#check shifted_inverse
#check proper_kernel_cube_line
#check common_stable_side
#check common_inverse
#check tail_flip
#check line_scalar
#check literal_nine_from_flip
#check selected_split_dim_four_nine
#print axioms nil_shrink
#print axioms high_nil_range_le_one
#print axioms quotient_square_to_zero
#print axioms shifted_inverse
#print axioms proper_kernel_cube_line
#print axioms common_stable_side
#print axioms common_inverse
#print axioms tail_flip
#print axioms line_scalar
#print axioms literal_nine_from_flip
#print axioms selected_split_dim_four_nine

open P036F3SplitNine
theorem concrete_dim_four_consumer:PlenaryAt m weight 9:=by
  letI : FiniteDimensional K S := FiniteDimensional.of_finrank_pos (by rw [Wdimension];decide)
  exact selected_split_dim_four_nine m weight E n S (by rw [Wdimension]) conditions
    P036F3SplitDimAudit.witness_chosen ⟨p,p_idempotent⟩
theorem exact_selected_dim_four:
    Module.finrank K S=4 ∧ Conditions m weight E n S ∧
    (∃p':V,weight p'=1∧m p' p'=p') ∧
    ChosenPrincipalCubic m weight ((0:K)-1) ((2:K)-0) (-(2:K)) ∧
    ¬PlenaryAt m weight 8 ∧ IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  P036F3SplitDimAudit.exact_minimal_dimension_witness
#print axioms concrete_dim_four_consumer
#print axioms exact_selected_dim_four
end P036F3SplitSmallDimAudit
