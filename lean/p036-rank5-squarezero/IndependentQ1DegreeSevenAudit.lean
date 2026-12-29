import RankFiveQ1OriginalDegree
import RankFiveQ1BroadAudit
import RankFiveQ1DoubleAudit
import RankFiveSharpThreeWitness

noncomputable section
namespace IndependentQ1DegreeSevenAudit
open RankFiveQ1DoubleWord
theorem six_word_negative :
    word (1:Module.End ℚ ℚ) 0 [true,true,true,true,true,true] ≠ 0 := by
  intro h
  have hh:=congrArg (fun f:Module.End ℚ ℚ=>f 1) h
  norm_num [word,letter] at hh
theorem six_word_zero :
    word (0:Module.End ℚ ℚ) 1 [false,true,false,true,true,true,true,true] = 0 := by
  simp [word,letter]
#check @RankFiveQ1OriginalDegree.original_degree_seven
#check @RankFiveQ1NormalizeWords.original_six_words
#check @RankFiveQ1SixWords.normalized_six_words
#check @RankFiveQ1SixWords.kernel_four_words
#check @RankFiveQ1DistinctGlue.distinct_four_words
#check @RankFiveQ1RepeatedGlue.repeated_four_words
#check @RankFiveQ1Degree.every_iterate_bound
#check @RankFiveSharpThreeWitness.exact_rank_five
#check @RankFiveSharpThreeWitness.actual_degree_three
#print axioms RankFiveQ1OriginalDegree.original_degree_seven
#print axioms RankFiveQ1OriginalDegree.eval_iterate
#print axioms RankFiveQ1NormalizeWords.original_six_words
#print axioms RankFiveQ1SixWords.kernel_four_words
#print axioms RankFiveQ1DistinctGlue.distinct_four_words
#print axioms RankFiveQ1RepeatedGlue.repeated_four_words
#print axioms RankFiveQ1Degree.every_iterate_bound
#print axioms RankFiveQ1BroadAudit.actual_quadratic_not_enough
#print axioms RankFiveQ1DoubleAudit.insufficient_nilpotence
#print axioms RankFiveSharpThreeWitness.exact_rank_five
#print axioms RankFiveSharpThreeWitness.actual_degree_three
#print axioms six_word_negative
#print axioms six_word_zero
end IndependentQ1DegreeSevenAudit
