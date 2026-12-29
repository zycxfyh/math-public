import MatchDenseLower
namespace MatchingCount.DenseAnnouncement
open MemoTree

theorem eight_key_counts :
    pairCount (bitOrder (q:=2) noBits) (denseTarget (by decide:0<2))=0 ∧
    pairCount (bitOrder (q:=2) (oneBit 0)) (denseTarget (by decide:0<2))=1 ∧
    pairCount (bitOrder (q:=2) (oneBit 1)) (denseTarget (by decide:0<2))=1 := by decide

theorem eight_key_sensitive_control :
    sensitive (0:Fin 2) ((1:Key 4),2) ∧ ¬sensitive (1:Fin 2) ((1:Key 4),2) := by unfold sensitive; decide

def ascendingBad (q v:Nat) (f:Nat→Bool) : Nat :=
  let i:=blockOf v
  let s:=slotOf v
  if s=0 then 2*i
  else if s=3 then 2*q+2*i+1
  else if (s=1 ∧ f i=true) ∨ (s=2 ∧ f i=false) then 2*i+1
  else 2*q+2*i

theorem ascending_high_negative :
    ¬ ascendingBad 2 1 noBits<ascendingBad 2 6 noBits ∧
    ascendingBad 2 1 (oneBit 0)<ascendingBad 2 6 (oneBit 0) ∧
    ascendingBad 2 1 (oneBit 1)<ascendingBad 2 6 (oneBit 1) := by decide

theorem eight_key_zero_lower (t:MemoTree.Tree (Constraint 4) Bool)
    (hc:∀ p:Order 4,Function.Injective p →
      (run (orderOracle p) t).1=decide (pairCount p (3:Key 4)=0)) :
    2≤(run (orderOracle (bitOrder (q:=2) noBits)) t).2.length :=
  announcement_zero_test_lower (by decide :0<2) t hc

#check announcement_count_lower
#check announcement_zero_test_lower
#print axioms bitOrder_inj
#print axioms noBits_count
#print axioms oneBit_count
#print axioms sensitive_unique
#print axioms sensitiveCode_eq
#print axioms run_leaf_agree
#print axioms sensitive_path_lower
#print axioms announcement_count_lower
#print axioms announcement_zero_test_lower
#print axioms eight_key_counts
#print axioms eight_key_sensitive_control
#print axioms ascending_high_negative
#print axioms eight_key_zero_lower
end MatchingCount.DenseAnnouncement

