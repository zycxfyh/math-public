import P022Chernikov

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter commutatorElement

/-- The trivial subgroup in a finite cyclic group gives a concrete presentation. -/
noncomputable def cyclic3Presentation : PeriodicRadicableFiniteQuotient
    (Multiplicative (ZMod 3)) where
  subgroup := ⊥
  normal := inferInstance
  finiteQuotient := Finite.of_surjective
    (QuotientGroup.mk' (⊥ : Subgroup (Multiplicative (ZMod 3))))
    (QuotientGroup.mk'_surjective _)
  radicable := by
    intro a ha n hn
    have he : a = 1 := Subgroup.mem_bot.mp ha
    exact ⟨1,Subgroup.one_mem _,by simp [he]⟩
  periodic := by
    intro g
    refine ⟨3,by decide,?_⟩
    exact (by decide +kernel : ∀ x : Multiplicative (ZMod 3), x ^ (3 : ℕ) = 1) g

theorem cyclic3_literal_class_two : LiteralClassTwo (Multiplicative (ZMod 3)) := by
  intro x y z
  simp [gcom,mul_comm,mul_left_comm,mul_assoc]

theorem cyclic3_presentation_no_witness : ¬ (Multiplicative (ZMod 3)) ⊨ witnessSentence :=
  periodic_radicable_not_witness cyclic3Presentation cyclic3_literal_class_two

theorem cyclic3_top_not_radicable :
    ¬ (∃ x : Multiplicative (ZMod 3), x ^ (3 : ℕ) = Multiplicative.ofAdd (1 : ZMod 3)) := by
  decide +kernel

theorem literal_periodic_fresh {ι : Type*} (M : ι → Type*) [∀ i, Group (M i)]
    (hM : ∀ i, Nonempty (PeriodicRadicableFiniteQuotient (M i))) (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) :=
  not_ultraproduct_periodic_radicable M hM U

-- #print axioms periodic_radicable_central
-- #print axioms finite_commutatorSet_of_central_quotient
-- #print axioms periodic_radicable_not_witness
-- #print axioms not_ultraproduct_fg_or_periodic_radicable
-- #print axioms not_ultraproduct_periodic_radicable
-- #print axioms cyclic3Presentation
-- #print axioms cyclic3_literal_class_two
-- #print axioms cyclic3_presentation_no_witness
-- #print axioms cyclic3_top_not_radicable
-- #print axioms literal_periodic_fresh
end P022
