import IndependentStrong
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero
open MemoTree hiding Tree

def encodeNoFlip {m : Nat} (c : Constraint m) : Option ((Fin m × Fin m) × Bool) :=
  (encodeCross c).map (fun p => (p.1,false))
def badMemo {m : Nat} (t : MatchingCount.Tree m) : SmallTree m :=
  toRepresentative (compile localAnswer encodeNoFlip (fromOriginal t) ∅ (fun _=>false))

theorem reversed_mutant_rejected :
    repEval (fun i : Fin 2=>i) (badMemo reverseControl) ≠
      repEval (fun i : Fin 2=>i) (memoCompress reverseControl) := by decide
#print axioms reversed_mutant_rejected
end MatchingCount.FullPair

