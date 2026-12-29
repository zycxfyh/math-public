import P036F3SplitMinimalDim
import P036F3SplitDimWitness
/- Fresh independent consumer: selected split row only, no claim about
   the minimum dimension in the entire F3 class. -/
noncomputable section
namespace P036F3SplitDimAudit
open Q0Native P036F3Irreducible
#check nil_six_dim_three
#check original_chosen_annihilator
#check split_six_to_three
#check split_small_three
#check original_split_dim_three_at_most_eight
#check original_split_requires_four
#check P036F3SplitNine.W_to_S
#check P036F3SplitNine.Wdimension
#check P036F3SplitNine.witness_at_four
#print axioms nil_six_dim_three
#print axioms original_chosen_annihilator
#print axioms split_six_to_three
#print axioms split_small_three
#print axioms original_split_dim_three_at_most_eight
#print axioms original_split_requires_four
#print axioms P036F3SplitNine.W_to_S
#print axioms P036F3SplitNine.Wdimension
#print axioms P036F3SplitNine.witness_at_four

open P036F3SplitNine
theorem witness_chosen :
    ChosenPrincipalCubic m weight ((0:K)-1) ((2:K)-0) (-(2:K)):=by
  intro x hx
  have hh:=split_cubic x hx
  have h2:(2:K)=-1:=by decide
  simpa [h2,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh
theorem exact_minimal_dimension_witness:
    Module.finrank K S=4 ∧ Conditions m weight E n S ∧
    (∃p':V,weight p'=1∧m p' p'=p') ∧
    ChosenPrincipalCubic m weight ((0:K)-1) ((2:K)-0) (-(2:K)) ∧
    ¬PlenaryAt m weight 8 ∧ IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  ⟨Wdimension,conditions,⟨p,p_idempotent⟩,witness_chosen,no_plenary8,exact9⟩
#print axioms witness_chosen
#print axioms exact_minimal_dimension_witness
#check exact_minimal_dimension_witness
end P036F3SplitDimAudit
