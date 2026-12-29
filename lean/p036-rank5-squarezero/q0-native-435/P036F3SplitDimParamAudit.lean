import P036F3SplitDimParamOriginal
import P036F3SplitSmallDimAudit
/- Independent import and one genuine nonzero observation of the new
   generic sequence-value bridge, not a replay of any older model. -/
noncomputable section
namespace P036F3SplitDimParamAudit
open Module Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3SplitDimParam
#check actual_sequence_value
#check shifted_inverse_pow
#check proper_kernel_high_line
#check tailN_flip
#check common_line_sign
#check tailN_sign
#check chart_even_value
#check eval_filter_zero
#check literal_from_filter
#check original_selected_split_param_bound
#check selected_split_dim_five_at_most_eleven
#check selected_split_dim_six_at_most_thirteen
#check shape_five
#check shape_six
#print axioms actual_sequence_value
#print axioms shifted_inverse_pow
#print axioms proper_kernel_high_line
#print axioms tailN_flip
#print axioms common_line_sign
#print axioms tailN_sign
#print axioms chart_even_value
#print axioms eval_filter_zero
#print axioms literal_from_filter
#print axioms original_selected_split_param_bound
#print axioms selected_split_dim_five_at_most_eleven
#print axioms selected_split_dim_six_at_most_thirteen
#print axioms shape_five
#print axioms shape_six

/-- A genuinely nonzero even difference: s(n)=n in F3, B=I, g(n)=2.
    Mutating the exact value to zero must be rejected. -/
theorem nonzero_shift_value:
    ev (shift F) (recurrenceCoeffs [1]) (fun i:Nat=>(i:F)) 0=2:=by
  have hstep:∀n:Nat,(2:F)=(1:End F F) (2:F):=by intro n;simp
  have hdiff:∀n:Nat,((2*n+2:Nat):F)-((2*n:Nat):F)=(1:End F F) (2:F):=by
    intro n
    simp [Nat.cast_add]
  have h:=actual_sequence_value [1] (1:End F F)
    (fun i:Nat=>(i:F)) (fun _=>2) (1:End F F) hstep hdiff 0
  simpa [ev,sc] using h

open P036F3SplitNine
theorem concrete_consumer_eleven_and_thirteen:PlenaryAt m weight 11∧PlenaryAt m weight 13:=by
  letI : FiniteDimensional K S := FiniteDimensional.of_finrank_pos (by rw [Wdimension];decide)
  exact ⟨selected_split_dim_five_at_most_eleven m weight E n S
    (by rw [Wdimension];decide) conditions P036F3SplitDimAudit.witness_chosen ⟨p,p_idempotent⟩,
    selected_split_dim_six_at_most_thirteen m weight E n S
    (by rw [Wdimension];decide) conditions P036F3SplitDimAudit.witness_chosen ⟨p,p_idempotent⟩⟩
#print axioms nonzero_shift_value
#print axioms concrete_consumer_eleven_and_thirteen
end P036F3SplitDimParamAudit
