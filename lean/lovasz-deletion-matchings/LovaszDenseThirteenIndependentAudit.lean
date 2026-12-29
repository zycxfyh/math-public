import LovaszDenseThirteenFinal
namespace LovaszMin.DenseColour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def auditAlternateRow : Row := ((rowsForRoots ![0,0,0] (some 1) ![2,12,8,0])[0]?).getD ⟨![0,0,0,0],[]⟩
def auditForcedRow : Row := ((rowsForRoots ![0,0,0] (some 1) ![2,12,8,1])[3]?).getD ⟨![0,0,0,0],[]⟩
theorem audit_alt_positive : fastCheck (edgeAt auditAlternateRow) auditAlternateRow.roots 32552977=true := by decide +kernel
theorem audit_force_positive : fastCheck (edgeAt auditForcedRow) auditForcedRow.roots 35161173=true := by decide +kernel
theorem audit_alt_missing_edge : fastCheck (edgeAt auditAlternateRow) auditAlternateRow.roots 32552976=false := by decide +kernel
theorem audit_force_missing_edge : fastCheck (edgeAt auditForcedRow) auditForcedRow.roots 35161172=false := by decide +kernel
theorem audit_wrong_omitted_index : fastCheck (edgeAt auditForcedRow) auditForcedRow.roots 34112597=false := by decide +kernel
theorem audit_wrong_alternate_sentinel : fastCheck (edgeAt auditAlternateRow) auditAlternateRow.roots 47121=false := by decide +kernel
theorem audit_truncated_word_list : fastRows [auditAlternateRow] []=false := by decide +kernel

#check labeled_high_at_most_five13
#check native_high_at_most_five13
#check exact_five_attained
#print axioms labeled_high_at_most_five13
#print axioms native_high_at_most_five13
#print axioms exact_five_attained
#print axioms all_rows
#print axioms audit_alt_positive
#print axioms audit_force_positive
#print axioms audit_alt_missing_edge
#print axioms audit_force_missing_edge
#print axioms audit_wrong_omitted_index
#print axioms audit_wrong_alternate_sentinel
#print axioms audit_truncated_word_list
end LovaszMin.DenseColour
