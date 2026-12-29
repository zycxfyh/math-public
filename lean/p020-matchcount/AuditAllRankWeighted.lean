import MatchWeightGeneralTerminal
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower SelectionLift RankTwo.AnnZero.ExactCandidate

#check mode_largest
#check mode_tie_exact
#check legalSets_exact
#check empty_mode_lower
#check fresh_gain_general
#check adversaryAt
#check mode_worst_bound
#check mode_worst_log_lower

theorem tie_6_4 : mode 6 4=1 ∧ A 6 4 0=240 ∧ A 6 4 1=240 ∧ A 6 4 2=15 := by decide
theorem median_mode_96 : mode 96 96=24 := by decide
theorem rank_quarter_96 : mode 96 24=1 ∧ bonus 96 24=1 := by decide
theorem rank_quarter_general {m k : Nat} (hk:k≤m) (h1:0<k) (h4:m≤4*k) :
    bonus m k=m/96 := dense_bonus hk h1 h4

theorem mode_lower_exists {m : Nat} (hm:32≤m) (k:Key m) (h2:2≤k.val+1) (hk:k.val+1≤m) :
    ∃ C W,PathExact k none C∧WorstExact k W∧
      A m (k.val+1) (mode m (k.val+1))*2^(k.val+bonus m (k.val+1))≤2^W ∧ W≤C := by
  obtain ⟨C,W,hC,hW,hWC⟩:=worst_exact_exists k
  exact ⟨C,W,hC,hW,mode_worst_bound hm k h2 hk W hW,hWC⟩

#print axioms param_step
#print axioms A_step
#print axioms mode_feasible
#print axioms mode_largest
#print axioms mode_tie_exact
#print axioms mode_median
#print axioms encode_toTag
#print axioms legalSets_exact
#print axioms mode_maximizes_legalSets
#print axioms empty_mode_lower
#print axioms outside_mass_general
#print axioms empty_mass_general
#print axioms fresh_gain_general
#print axioms selected_pair_card
#print axioms leaf_touched_general
#print axioms adversaryAt
#print axioms mode_adversary
#print axioms initial_general
#print axioms mode_legal
#print axioms mode_weighted_bound
#print axioms mode_worst_bound
#print axioms mode_worst_log_lower
#print axioms dense_bonus
#print axioms mode_lower_exists
#print axioms tie_6_4
#print axioms median_mode_96
#print axioms rank_quarter_96
end MatchingCount.DenseMode

