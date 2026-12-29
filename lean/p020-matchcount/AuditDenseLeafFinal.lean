import IndependentDenseLeaf
namespace MatchingCount.DenseLeaf
open RankTwo.AnnZero.ExactCandidate SelectionLift

#check MatchingCount.DenseLeaf.combinatorial_bound
#check MatchingCount.DenseLeaf.median_worst_lower_exists
#check MatchingCount.DenseLeaf.median_cost_lower

theorem eight_key_exact_exists_lower :
    ∃ A, PathExact (medianKey (m:=4) (by decide)) (some 1) A ∧ 9≤A := by
  obtain ⟨A,hA⟩:=exact_exists (medianKey (m:=4) (by decide)) (some 1)
    (median_legal (m:=4) (by decide))
  exact ⟨A,hA,eight_key_median_lower hA⟩

theorem six_key_exact_consistency : 6≤7 := by
  have hd : LeastExponent 3 2 := by
    refine ⟨by decide,?_⟩
    intro d h
    interval_cases d <;> decide
  have H := median_path_exact_lower (m:=3) (C:=7) (by decide) hd n6_median_match_r1_actual
  exact H

theorem self_trim_zero (p : Order 1) :
    actualCost p (trim (fun _ : Order 1=>True)
      (Tree.ask (0:Key 1) 0 (Tree.leaf 0) (Tree.leaf 1)))=0 := by
  classical
  simp [trim,actualCost]

theorem self_trim_no_extra_leaves :
    liveLeaves (fun _ : Order 1=>True)
      (Tree.ask (0:Key 1) 0 (Tree.leaf 0) (Tree.leaf 1))=1 := by
  classical
  have h : ∃ p : Order 1, True := ⟨fun x=>x,True.intro⟩
  simp [liveLeaves,h]

theorem nine_not_eight :
    ¬ PathExact (medianKey (m:=4) (by decide)) (some 1) 8 :=
  fun h => (by decide : ¬ 9≤8) (eight_key_median_lower h)

#print axioms same_address_top
#print axioms trim_eval
#print axioms live_lower
#print axioms family_live_bound
#print axioms family_depth
#print axioms family_count_lower
#print axioms family_cost_lower
#print axioms family_realize
#print axioms legalSets_bound
#print axioms encode_injOn
#print axioms tags_card
#print axioms combinatorial_bound
#print axioms M_factorial
#print axioms M_step
#print axioms M_dense_base
#print axioms M_dense
#print axioms median_cost_lower
#print axioms median_legal
#print axioms median_worst_lower
#print axioms median_worst_lower_exists
#print axioms eight_key_exact_exists_lower
#print axioms six_key_exact_consistency
#print axioms self_trim_zero
#print axioms self_trim_no_extra_leaves
#print axioms nine_not_eight
end MatchingCount.DenseLeaf

