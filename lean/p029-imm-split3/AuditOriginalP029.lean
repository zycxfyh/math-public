import SplitThreeOriginalFinal
set_option autoImplicit false
namespace P029.AuditOriginal
open P029.SplitRing P029.FinalCatalog P029.OriginalFinal P029.ExtremeCatalog
open P029.ThreeTwoClassification P029.TwoTwoClassification P029.FixedRingIso
#check fixed_binary_split_classification
#check original_finitely_generated_catalog
#check P029.FinalCatalog.every_model_accepted
#check P029.FinalCatalog.model_unique
#check P029.DimensionMiddle.all_admissible_dimensions
#check P029.MiddleCoordinates.actual_middle_class
#check P029.TwoTwoClassification.binary_two_two_class_count
#check P029.ThreeTwoClassification.binary_three_two_class_count
theorem wrong_total_rejected : Nat.card Index≠106:=by rw [index_card]; decide
theorem regular_dual_distinct : ¬ Nonempty ((R K)≃ₗ[R K] DualRep K):=by
  rintro ⟨e⟩
  have h:=Nat.card_congr (outputInvariant e)
  rw [Nat.card_congr regularOutputs,Nat.card_congr dualOutputs] at h
  norm_num [H,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card] at h
theorem middle_two_three_distinct (m:GoodMarks K 2)(n:GoodMarks K 3):
    ¬ Nonempty (Rep m.val≃ₗ[R K] Rep n.val):=by
  rintro ⟨e⟩
  have h:=Nat.card_congr e.toEquiv
  rw [card_mid,card_mid] at h
  norm_num at h
theorem regular_middle_distinct {u:Nat}(m:GoodMarks K u):
    ¬ Nonempty ((R K)≃ₗ[R K] Rep m.val):=by
  rintro ⟨e⟩
  have h:=Nat.card_congr (outputInvariant e)
  rw [Nat.card_congr regularOutputs,Nat.card_congr (middleOutputs m)] at h
  norm_num [H,W,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card] at h
theorem dual_middle_distinct {u:Nat}(m:GoodMarks K u):
    ¬ Nonempty (DualRep K≃ₗ[R K] Rep m.val):=by
  rintro ⟨e⟩
  have h:=Nat.card_congr (outputInvariant e)
  rw [Nat.card_congr dualOutputs,Nat.card_congr (middleOutputs m)] at h
  norm_num [W,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card] at h
#print axioms fixed_binary_split_classification
#print axioms original_finitely_generated_catalog
#print axioms wrong_total_rejected
#print axioms regular_dual_distinct
#print axioms middle_two_three_distinct
#print axioms regular_middle_distinct
#print axioms dual_middle_distinct
end P029.AuditOriginal
