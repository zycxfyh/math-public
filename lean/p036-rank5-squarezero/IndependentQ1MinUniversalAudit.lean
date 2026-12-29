import RankFiveQ1MinUniversalDegree
import RankFiveQ1MinWitnessDimension
import IndependentQ1MinRepeatedAudit

noncomputable section
namespace IndependentQ1MinUniversalAudit
open RankFiveQ1MinUniversalDegree RankFiveQ1MinUniversalWords
open RankFiveQ1MinWitnessDimension RankFiveQ1SharpFourWitnessBridge
open RankFiveSharpFourWitness RankFiveQ1AmbientDegree RankFivePlenaryDegree MvPolynomial
open scoped BigOperators

/-- The actual rational, literal W6 witness is not merely a row-rank
model. Its original Conditions and dimension six are both proved;
any all-iterate cubic coordinate representation contradicts the
previous exact fourth finite difference of third squaring. -/
theorem exact_six_witness :
    Module.finrank ℚ Sflat=6 ∧
    ¬(∃B:Module.Basis (Fin (Module.finrank ℚ Sflat)) ℚ Sflat,
      ∃f:ℕ→P ℚ 1 (Module.finrank ℚ Sflat),
      ∃g:ℕ→Fin (Module.finrank ℚ Sflat)→P ℚ 1 (Module.finrank ℚ Sflat),
      (∀k,(f k).totalDegree≤3 ∧ ∀i,(g k i).totalDegree≤3) ∧
      ∀u:ℚ,∀w:Sflat,∀k,
        let η:Fin 1 ⊕ Fin (Module.finrank ℚ Sflat)→ℚ:=Sum.elim (fun _=>u) (B.equivFun w)
        ambientPlenary m (b 0+u • b 1+w.1) k=b 0+eval η (f k) • b 1+
          ∑i,eval η (g k i) • (B i).1) :=by
  refine ⟨dimension_six,?_⟩
  rintro ⟨B,f,g,hdeg,heval⟩
  exact RankFiveQ1SharpFourLineLower.no_cubic_any_basis B (f 3) (g 3) (hdeg 3).2 (fun u w=>heval u w 3)

#check @ambient_degree_three_small_any_field
#check @original_three_words_any_field
#check @RankFiveQ1MinDistinctFinal.normalized_distinct_three
#check @RankFiveQ1MinRepeated.normalized_repeated_three
#print axioms ambient_degree_three_small_any_field
#print axioms original_three_words_any_field
#print axioms RankFiveQ1MinDistinctFinal.normalized_distinct_three
#print axioms RankFiveQ1MinRepeated.normalized_repeated_three
#print axioms RankFiveQ1MinDistinctCases.choose_one_root
#print axioms RankFiveQ1MinDistinctOneDimBranch.branch_41
#print axioms RankFiveQ1MinDistinctTwoDimBranch.branch_32
#print axioms RankFiveQ1MinWitnessDimension.dimension_six
#print axioms RankFiveQ1SharpFourWitnessBridge.witness_conditions
#print axioms exact_six_witness
end IndependentQ1MinUniversalAudit