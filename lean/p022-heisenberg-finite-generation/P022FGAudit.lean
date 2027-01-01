import P022FGTerminal

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter commutatorElement

theorem sqSurj_zmod3 : SquareSurjective (Multiplicative (ZMod 3)) := by
  change ∀ x : ZMod 3, ∃ y : ZMod 3, y+y=x
  decide +kernel

theorem not_sqSurj_int : ¬ SquareSurjective (Multiplicative ℤ) := by
  intro h
  obtain ⟨x,hx⟩ := h (Multiplicative.ofAdd (1 : ℤ))
  change x.toAdd + x.toAdd = 1 at hx
  omega

theorem not_sqSurj_zmod2 : ¬ SquareSurjective (Multiplicative (ZMod 2)) := by
  change ¬ ∀ x : ZMod 2, ∃ y : ZMod 2, y+y=x
  decide +kernel

theorem finite_commSet_control :
    Finite (commutatorSet (Multiplicative (ZMod 3))) := by
  apply finite_commutatorSet_of_fg sqSurj_zmod3
  intro x y z
  simp [gcom,mul_comm,mul_left_comm,mul_assoc]

theorem literal_fresh_terminal {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] [∀ i, IsMulFG (M i)] (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) :=
  not_ultraproduct_finitely_generated M U

#print axioms finite_commGroup_of_sqSurj
#print axioms finite_abelianization
#print axioms commutator_le_center_of_literal
#print axioms finite_commutatorSet_of_fg
#print axioms squareSet_mem_commutatorSet
#print axioms finite_square_domain
#print axioms finite_domain_no_witness
#print axioms squareRootSentence_realize
#print axioms classTwoSentence_realize
#print axioms rational_square_surjective
#print axioms rational_literal_class_two
#print axioms rational_squareRootSentence
#print axioms rational_classTwoSentence
#print axioms fg_class_two_square_surj_not_witness
#print axioms not_ultraproduct_finitely_generated
#print axioms sqSurj_zmod3
#print axioms not_sqSurj_int
#print axioms not_sqSurj_zmod2
#print axioms finite_commSet_control
#print axioms literal_fresh_terminal
end P022
