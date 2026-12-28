import MatchFullStrong
import IndependentFullPair
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate

theorem full_pair_rank4_exact {m C : Nat} (hm:4≤m)
    (hOpt : RepPathExact (by decide : 0<2) (by omega : 2≤m) C) :
    PathExact (fullTarget (by decide :0<2) (by omega :2≤m)) (some 2) (C+2) := by
  exact full_pair_strong_sandwich (by decide :2≤2) (by omega :2*2≤m) hOpt

theorem eight_key_full_pairs_exact : PathExact (3:Key 4) (some 2) 6 := by
  have hd : LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro e h
    have he:e=0:=by omega
    subst e
    decide
  exact full_pair_rank4_exact (by decide :4≤4) (rep_second_even_exact (by decide :2≤2) hd)

def reverseControl : MatchingCount.Tree 2 :=
  .ask 0 2 (.ask 2 0 (.leaf 2) (.ask 0 1 (.leaf 0) (.leaf 2)))
    (.ask 2 0 (.leaf 2) (.leaf 0))

theorem reverse_true_control :
    repEval (fun i : Fin 2=>i) (memoCompress reverseControl)=0 ∧
    repCost (fun i : Fin 2=>i) (memoCompress reverseControl)=1 := by decide

theorem reverse_false_control :
    repEval (fun i : Fin 2=>⟨1-i.val,by omega⟩) (memoCompress reverseControl)=1 ∧
    repCost (fun i : Fin 2=>⟨1-i.val,by omega⟩) (memoCompress reverseControl)=1 := by decide

#check full_pair_strong_sandwich
#check full_pair_rank4_exact
#check eight_key_full_pairs_exact
#print axioms MatchingCount.DistinctCharge.budget_two_internal
#print axioms MatchingCount.DistinctCharge.budget_internal_duplicate
#print axioms MatchingCount.DemoteGeometry.demoteOrder_trace
#print axioms MatchingCount.DemoteGeometry.demoteOrder_changes_target
#print axioms MatchingCount.MemoTree.compile_run
#print axioms MatchingCount.MemoTree.compile_empty_cost
#print axioms memoCompress_path
#print axioms memoCompress_correct
#print axioms must_winner_internal
#print axioms choose_unqueried
#print axioms penultimate_demote
#print axioms full_pair_two_discard
#print axioms full_pair_strong_sandwich
#print axioms full_pair_rank4_exact
#print axioms eight_key_full_pairs_exact
#print axioms reverse_true_control
#print axioms reverse_false_control
end MatchingCount.FullPair

