import P022FGSentences

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter

theorem fg_class_two_square_surj_not_witness (G : Type*) [Group G] [IsMulFG G]
    (hs : SquareSurjective G) (hc : LiteralClassTwo G) : ¬ G ⊨ witnessSentence := by
  intro h
  obtain ⟨u,v,hW⟩ := (witnessSentence_realize G).mp h
  letI : Finite (commutatorSet G) := finite_commutatorSet_of_fg hs hc
  letI : Finite {x : G // squareSet u v x} := finite_square_domain u v
  exact finite_domain_no_witness u v hW

/-- The factors may be infinite and need not themselves be class two or
square-surjective everywhere. Łoś transfers all three conditions on the same
ultrafilter-large set; finite generation is an external hypothesis on factors. -/
theorem not_ultraproduct_finitely_generated {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] [∀ i, IsMulFG (M i)] (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) := by
  intro he
  have heq := elementarilyEquivalent_iff.mp he
  have hs : ((U : Filter ι).Product M) ⊨ squareRootSentence :=
    (heq squareRootSentence).mp rational_squareRootSentence
  have hc : ((U : Filter ι).Product M) ⊨ classTwoSentence :=
    (heq classTwoSentence).mp rational_classTwoSentence
  have hw : ((U : Filter ι).Product M) ⊨ witnessSentence :=
    (heq witnessSentence).mp rational_realizes
  have es := (Ultraproduct.sentence_realize (M:=M) (u:=U) squareRootSentence).mp hs
  have ec := (Ultraproduct.sentence_realize (M:=M) (u:=U) classTwoSentence).mp hc
  have ew := (Ultraproduct.sentence_realize (M:=M) (u:=U) witnessSentence).mp hw
  have ef : ∀ᶠ i : ι in (U : Filter ι), False :=
    ((es.and ec).and ew).mono (fun i h =>
      fg_class_two_square_surj_not_witness (M i)
        ((squareRootSentence_realize (M i)).mp h.1.1)
        ((classTwoSentence_realize (M i)).mp h.1.2) h.2)
  exact (Ultrafilter.neBot U).ne (Filter.eventually_false_iff_eq_bot.mp ef)

end P022
