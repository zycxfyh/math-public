import P022SquareAudit
open FirstOrder FirstOrder.Language
open scoped FirstOrder
namespace P022Fresh
#check P022.Heisenberg.center_coordinates
#check P022.Heisenberg.class_two
#check P022.Heisenberg.scaled_central_product
#check P022.finite_no_witness
#check P022.witnessSentence_realize
#check P022.not_ultraproduct_finite
#print axioms P022.Heisenberg.center_coordinates
#print axioms P022.Heisenberg.class_two
#print axioms P022.Heisenberg.scaled_central_add
#print axioms P022.Heisenberg.scaled_central_product
#print axioms P022.finite_no_witness
#print axioms P022.Heisenberg.rat_no_square_two
#print axioms P022.Heisenberg.rational_witness
#print axioms P022.witnessSentence_realize
#print axioms P022.rational_realizes
#print axioms P022.finite_not_realizes
#print axioms P022.not_ultraproduct_finite
#print axioms P022.Heisenberg.f3_nononto_clause_false
#print axioms P022.Heisenberg.f3_sentence_false
example : P022.Heisenberg ℚ ⊨ P022.witnessSentence := P022.rational_realizes
example : ¬P022.Heisenberg (ZMod 3) ⊨ P022.witnessSentence := P022.Heisenberg.f3_sentence_false
end P022Fresh
