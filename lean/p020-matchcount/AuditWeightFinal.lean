import MatchWeightTerminal
namespace MatchingCount.WeightedLower
open DenseLeaf RankTwo.AnnZero.ExactCandidate SelectionLift

theorem exponent_le_self {m d : Nat} (hd:LeastExponent m d) : d≤m := by
  have hp : ∀ n : Nat, n≤2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hh:0<2^n:=by positivity
      omega
  exact exponent_lower hd (hp m)

theorem weighted_median_worst_lower_sub {m d W : Nat} (hm:32≤m) (hd:LeastExponent m d)
    (hW:WorstExact (medianKey (m:=m) (by omega :3≤m)) W) :
    3*m-1-d+m/96≤W := by
  have H:=weighted_median_worst_lower hm hd hW
  have hd':d≤m:=exponent_le_self hd
  omega

theorem ninety_six_pairs_lower {C : Nat}
    (h:PathExact (medianKey (m:=96) (by decide)) (some 24) C) : 281≤C := by
  have hd:LeastExponent 96 7:=by
    refine ⟨by decide,?_⟩
    intro d h
    interval_cases d <;> decide
  have H:=weighted_median_path_lower (m:=96) (d:=7) (by decide) hd h
  omega

theorem old_only_280_impossible : ¬PathExact (medianKey (m:=96) (by decide)) (some 24) 280 :=
  fun h=>(by decide:¬281≤280) (ninety_six_pairs_lower h)

theorem exact_ninety_six_exists : ∃ C, PathExact (medianKey (m:=96) (by decide)) (some 24) C ∧ 281≤C := by
  obtain ⟨C,h⟩:=exact_exists (medianKey (m:=96) (by decide)) (some 24) (median_legal (m:=96) (by decide))
  exact ⟨C,h,ninety_six_pairs_lower h⟩

theorem two_labels_merge_control : components ({0,1}:Finset (Key 1)) [(0,1)]=1 := by decide
theorem two_labels_fresh_control : weight ({0,1}:Finset (Key 1)) []=2 := by decide
theorem repeated_control : components ({0,1}:Finset (Key 1)) [(1,0),(0,1)]=1 := by decide
theorem self_control : touched ([(0,0)]:State 1)=∅ := by decide

#check weighted_median_worst_lower_sub
#check weighted_median_exists
#check fresh_gain
#check adversary_path
#print axioms comp_step_diff
#print axioms weight_diff
#print axioms fresh_rep
#print axioms prio_realize
#print axioms comp_orient
#print axioms fresh_out_orient
#print axioms potential_branches
#print axioms fresh_potential
#print axioms partition_mass
#print axioms map_feasible_iff
#print axioms map_components
#print axioms map_value
#print axioms mass_transport
#print axioms pairPerm_preserve
#print axioms flip_preserve
#print axioms out_mass_equal
#print axioms empty_mass_equal
#print axioms freeKeys_card
#print axioms weighted_double_count
#print axioms outside_mass_bound
#print axioms empty_count
#print axioms empty_mass_bound
#print axioms fresh_gain
#print axioms leaf_connected
#print axioms leaf_same_top
#print axioms leaf_potential_one
#print axioms leaf_touched
#print axioms progress_step
#print axioms choose_fresh
#print axioms adversary_path
#print axioms initial_potential
#print axioms gain_power
#print axioms weighted_median_cost_additive
#print axioms weighted_median_worst_lower
#print axioms weighted_median_exists
#print axioms weighted_median_worst_lower_sub
#print axioms ninety_six_pairs_lower
#print axioms old_only_280_impossible
#print axioms exact_ninety_six_exists
#print axioms two_labels_merge_control
#print axioms two_labels_fresh_control
#print axioms repeated_control
#print axioms self_control
end MatchingCount.WeightedLower

