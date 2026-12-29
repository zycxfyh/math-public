import P036F3SplitDimensionBasic
import P036F3SplitNineExact
/- UNCOMPILED minimal-dimension sharpness bridge: existing actual six-
   dimensional algebra is used without rechecking any of its proof. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native

def W_to_S:W ≃ₗ[K] S where
  toFun y:=⟨liftW y,⟨rfl,rfl⟩⟩
  invFun x:=x.1.2.2
  left_inv _:=rfl
  right_inv x:=by
    apply Subtype.ext
    change (0,0,x.1.2.2)=x.1
    exact Prod.ext x.property.1.symm (Prod.ext x.property.2.symm rfl)
  map_add' x y:=by
    apply Subtype.ext
    exact map_add liftW x y
  map_smul' c x:=by
    apply Subtype.ext
    exact map_smul liftW c x

theorem Wdimension:Module.finrank K S=4:=by
  calc
    Module.finrank K S=Module.finrank K W:=W_to_S.finrank_eq.symm
    _=4:=by simp [W,Module.finrank_fintype_fun_eq_card]

theorem witness_at_four:
    Module.finrank K S=4 ∧ Conditions m weight E n S ∧
    (∃p':V,weight p'=1∧m p' p'=p') ∧
    (∀x:V,weight x=1→(pp m x 4-pp m x 3)-(pp m x 3-pp m x 2)-
      (pp m x 2-pp m x 1)+(pp m x 1-pp m x 0)=0) ∧
    (TrainAt m weight 4∧∀r<4,¬TrainAt m weight r) ∧
    IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  ⟨Wdimension,actual_split_exact_nine⟩

#print axioms Wdimension
#print axioms witness_at_four
end P036F3SplitNine
