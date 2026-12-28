import LovaszElevenFinal
namespace LovaszMin.ElevenIndependentAudit
open ElevenPackedData ElevenFinal ElevenFinalControls ElevenPackedGroup ElevenResidualSemantics

-- Independent import of the final native theorem, not the internal Boolean checker.
#check original_t4_excludes_through_twelve
#check minimum_counterexample_order
#check FourQualification.original_t4_exists_thirteen
#check LovaszMin.SevenStrongAudit.original_order_five
#check LovaszMin.SevenStrongAudit.original_order_seven
#check LovaszMin.SevenStrongAudit.original_order_nine

theorem literal_alt_count : alt0.size+alt1.size+alt2.size=250 := by decide +kernel
theorem literal_row_count : table00.good.size+table10.good.size+table20.good.size=6741 := by decide +kernel
theorem literal_residual_pair_count : res0.size+res1.size+res2.size=124 := by decide +kernel
def residualCaseCount (rs:Array Residual) : Nat := (rs.toList.map (fun r=>r.cases.size)).sum
theorem literal_root_case_count : residualCaseCount res0+residualCaseCount res1+residualCaseCount res2=153 := by decide +kernel

#print axioms ElevenNormalized.normalized_of_bad
#print axioms ElevenRowSemantics.profile_reject
#print axioms table00Certified
#print axioms table01Certified
#print axioms table10Certified
#print axioms table11Certified
#print axioms table20Certified
#print axioms table21Certified
#print axioms profile0Certified
#print axioms profile1Certified
#print axioms profile2Certified
#print axioms original_t4_excludes_through_twelve
#print axioms minimum_counterexample_order
#print axioms FourQualification.original_t4_exists_thirteen
#print axioms literal_alt_count
#print axioms literal_row_count
#print axioms literal_residual_pair_count
#print axioms literal_root_case_count
#print axioms reject_wrong_pair_index
#print axioms reject_wrong_closure_transition
#print axioms reject_empty_alternate_mate
#print axioms reject_flipped_column_bit
#print axioms reject_empty_residual_cases
#print axioms reject_uncovered_compatible_row
end LovaszMin.ElevenIndependentAudit
