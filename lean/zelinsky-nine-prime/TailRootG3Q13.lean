import TailRootG3Q13Child17
import TailRootG3Q13Child19
import TailRootG3Q13Child23
import TailRootG3Q13Child29
import TailRootG3Q13Child31
import TailRootG3Q13Child37
namespace Zelinsky.NineDraft
theorem tailRootG3Q13 : fastEmpty 3 7 13 39 48 = true := by
  have h : fastCandidates 3 13 39 48 7 = [17,19,23,29,31,37] := by decide +kernel
  rw [fastEmpty, h]
  simp only [List.all_cons,List.all_nil,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,tailRootG3Q13Child17,tailRootG3Q13Child19,tailRootG3Q13Child23,tailRootG3Q13Child29,tailRootG3Q13Child31,tailRootG3Q13Child37,Bool.true_and]
#print axioms tailRootG3Q13
end Zelinsky.NineDraft
