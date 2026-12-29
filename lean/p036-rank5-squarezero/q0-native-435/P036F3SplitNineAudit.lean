import P036F3SplitNineExact
/- Independent import of the new concrete algebra, including the exact
   principal index and literal recurrence lower control. -/
namespace P036F3SplitNineAudit
open Q0Native P036F3SplitNine

#check P036F3SplitNine.V
#check P036F3SplitNine.S
#check P036F3SplitNine.split
#check P036F3SplitNine.p_idempotent
#check P036F3SplitNine.generated
#check P036F3SplitNine.principal5
#check P036F3SplitNine.no_train_four
#check P036F3SplitNine.rank_exact
#check P036F3SplitNine.conditions
#check P036F3SplitNine.affine_fourth
#check P036F3SplitNine.C_fourth
#check P036F3SplitNine.C_cube_d
#check P036F3SplitNine.even_fourth_chart
#check P036F3SplitNine.upper9
#check P036F3SplitNine.obs_small
#check P036F3SplitNine.obs8
#check P036F3SplitNine.no_plenary8
#check P036F3SplitNine.exact9
#check P036F3SplitNine.split_cubic
#check P036F3SplitNine.actual_split_exact_nine

#print axioms P036F3SplitNine.split
#print axioms P036F3SplitNine.p_idempotent
#print axioms P036F3SplitNine.generated
#print axioms P036F3SplitNine.dcol_formula
#print axioms P036F3SplitNine.principal5
#print axioms P036F3SplitNine.no_train_four
#print axioms P036F3SplitNine.rank_exact
#print axioms P036F3SplitNine.conditions
#print axioms P036F3SplitNine.affine_fourth
#print axioms P036F3SplitNine.C_fourth
#print axioms P036F3SplitNine.C_cube_d
#print axioms P036F3SplitNine.even_fourth_chart
#print axioms P036F3SplitNine.upper9
#print axioms P036F3SplitNine.obs_small
#print axioms P036F3SplitNine.obs8
#print axioms P036F3SplitNine.no_plenary8
#print axioms P036F3SplitNine.exact9
#print axioms P036F3SplitNine.split_cubic
#print axioms P036F3SplitNine.actual_split_exact_nine

theorem witness :
    Conditions m weight E n S ∧ (∃p':V,weight p'=1∧m p' p'=p') ∧
    (∀x:V,weight x=1→(pp m x 4-pp m x 3)-(pp m x 3-pp m x 2)-
      (pp m x 2-pp m x 1)+(pp m x 1-pp m x 0)=0) ∧
    (TrainAt m weight 4∧∀r<4,¬TrainAt m weight r) ∧
    IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  P036F3SplitNine.actual_split_exact_nine
#print axioms witness
end P036F3SplitNineAudit
