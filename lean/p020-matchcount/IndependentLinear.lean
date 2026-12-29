import MatchWorstExact
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

theorem five_median_reverse_control :
    repEval (reverseRank : Fin 5→Fin 5) (fiveMedian (by decide : 5*1≤5) (0:Fin 1))=2 ∧
      repCost (reverseRank : Fin 5→Fin 5) (fiveMedian (by decide : 5*1≤5) (0:Fin 1))≤10 := by
  decide

theorem pivot_partition_control :
    partitionData (fun x:Fin 5=>x) (2:Fin 5) (restList (2:Fin 5)) =
      (({0,1}:Finset (Fin 5)),({3,4}:Finset (Fin 5))) := by decide

theorem minimum_pivot_negative :
    ¬ 3*((121/5+1)/2)≤(0:Nat)+1 ∧
      ¬ 10*(121-1-(0:Nat))≤7*121+12 := by decide

-- This instantiates the proven finite recursive construction above threshold;
-- it does not attempt to enumerate its intentionally large comparison tree.
theorem above_base_control : SelectBound 121 61 12100 :=
  linear_select_100 121 61 (by decide) (by decide)

theorem endpoint_modulus_control :
    ∃ C W,PathExact (0:Key 320000) none C ∧ WorstExact (0:Key 320000) W ∧
      W≤C ∧ 2*(C-W)≤640000 :=
  endpoint_modulus_exists (0:Key 320000) (by decide) (by decide :0<2)
    (by decide :160000*2*2*endpointRank (0:Key 320000)≤2*320000)

#check linear_select_100
#check unconditional_interval_screen
#check endpoint_gap
#check endpoint_epsilon
#check WorstExact
#check endpoint_worst_modulus
#check endpoint_modulus_exists
#print axioms sortingSelect_correct
#print axioms sortingSelect_cost
#print axioms small_select
#print axioms partition_eval
#print axioms partition_cost
#print axioms partition_rest
#print axioms fiveDisjoint
#print axioms fiveMedian_cost
#print axioms fiveMedian_evidence
#print axioms gather_eval
#print axioms gather_cost
#print axioms pivot_bounds
#print axioms high_card
#print axioms reverseSmall_eval
#print axioms upper_contained
#print axioms balanced_branches
#print axioms induction_budget
#print axioms recurseSubset_spec
#print axioms finishPivot_spec
#print axioms median_step
#print axioms linear_select_100
#print axioms unconditional_interval_screen
#print axioms endpoint_ordinary_upper
#print axioms endpoint_gap
#print axioms ceilGroups_spec
#print axioms epsilon_budget
#print axioms endpoint_epsilon
#print axioms exact_exists
#print axioms worst_exact_exists
#print axioms endpoint_worst_modulus
#print axioms endpoint_modulus_exists
#print axioms five_median_reverse_control
#print axioms pivot_partition_control
#print axioms minimum_pivot_negative
#print axioms above_base_control
#print axioms endpoint_modulus_control
end MatchingCount.SelectionLift

