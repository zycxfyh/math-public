import RankFiveQ1SharpFourLineLower
import RankFiveQ1RepeatedBranchControls
import IndependentQ1DistinctDegreeAudit
import IndependentQ1AnyFieldDegreeAudit

noncomputable section
namespace IndependentQ1UniversalSharpFourAudit
open RankFiveQ1SharpFourWords RankFiveQ1SharpFourDegree RankFiveQ1DoubleWord
open RankFiveExtension RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel
open RankFiveQ1Degree RankFivePlenaryDegree MvPolynomial

/-- Reuse the genuine original F5 nonzero-W monogenic example.
This tests the finite-field descent rather than pretending the
infinite-field conditional distinct theorem directly applies. -/
theorem actual_F5_four :
    (∀l:List Bool,4≤l.count true→word IndependentQ1AnyFieldDegreeAudit.d.A IndependentQ1AnyFieldDegreeAudit.d.B l=0) ∧
    (∀l:List Bool,3≤l.count true→word IndependentQ1AnyFieldDegreeAudit.d.A IndependentQ1AnyFieldDegreeAudit.d.B l IndependentQ1AnyFieldDegreeAudit.d.w0=0):=
  original_four_words_any_field IndependentQ1AnyFieldDegreeAudit.m IndependentQ1AnyFieldDegreeAudit.d
    (formulaMul_table _) IndependentQ1AnyFieldDegreeAudit.finite_generated IndependentQ1AnyFieldDegreeAudit.finite_rank
    (by decide) (by decide)

#check @ambient_degree_four_any_field
#check @degree_four_any_field
#check @original_four_words_any_field
#check @original_four_words
#check @RankFiveQ1RepeatedFour.normalized_repeated_words
#check @RankFiveQ1DistinctDegree.original_distinct_degree_four
#check @RankFiveQ1SharpFourWitnessBridge.witness_conditions
#check @RankFiveQ1SharpFourLineLower.no_cubic_any_basis
#check @RankFiveSharpFourOriginalLower.literal_minimum_degree
#print axioms ambient_degree_four_any_field
#print axioms degree_four_any_field
#print axioms original_four_words_any_field
#print axioms original_four_words
#print axioms RankFiveQ1RepeatedFour.normalized_repeated_words
#print axioms RankFiveQ1RepeatedNonzeroFour.nonzero_two_words
#print axioms RankFiveQ1RepeatedFullFacts.full_relations
#print axioms RankFiveQ1RepeatedFullFacts.source_rows
#print axioms RankFiveQ1RepeatedLongWords.seven_raw_zero
#print axioms RankFiveQ1RepeatedScale.scale_relations
#print axioms RankFiveQ1RepeatedScale.scale_seed_rows
#print axioms RankFiveQ1RepeatedScale.doubled_rows
#print axioms RankFiveQ1RepeatSZeroCoverage.operator_all
#print axioms RankFiveQ1RepeatSZeroCoverage.source_all
#print axioms RankFiveQ1RepeatD0Coverage.operator_all
#print axioms RankFiveQ1RepeatD0Coverage.source_all
#print axioms RankFiveQ1RepeatD2Coverage.operator_all
#print axioms RankFiveQ1RepeatD2Coverage.source_all
#print axioms RankFiveQ1RepeatedTransport.normalized_scale
#print axioms RankFiveQ1RepeatedTransport.transport_scale
#print axioms RankFiveQ1DistinctDegree.original_distinct_degree_four
#print axioms RankFiveQ1RepeatedBranchControls.rank
#print axioms RankFiveQ1RepeatedBranchControls.nonzero_cross
#print axioms RankFiveQ1RepeatedBranchControls.central_case
#print axioms RankFiveQ1RepeatedBranchControls.scaled_d0
#print axioms RankFiveQ1RepeatedBranchControls.scaled_d2
#print axioms actual_F5_four
#print axioms RankFiveQ1SharpFourWitnessBridge.witness_conditions
#print axioms RankFiveQ1SharpFourLineLower.cubic_delta_zero
#print axioms RankFiveQ1SharpFourLineLower.actual_line_delta
#print axioms RankFiveQ1SharpFourLineLower.no_cubic_any_basis
#print axioms RankFiveSharpFourOriginalLower.no_cubic_literal
#print axioms RankFiveSharpFourWitness.exact_rank_five
#print axioms IndependentSharpFourAudit.mutation_rejected
#print axioms IndependentQ1DistinctDegreeAudit.wrong_constant
#print axioms IndependentFieldExtensionAudit.degreeSix_vanishes
#print axioms IndependentFieldExtensionAudit.degreeSix_nonzero
end IndependentQ1UniversalSharpFourAudit
