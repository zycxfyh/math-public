import MatchPairPrefixMedian
namespace MatchingCount.PairPrefix
open DenseLeaf WeightedLower FullPair DenseMode
#check @restricted_full_pair_bound
#check @restricted_median_bound
#check @prefix_potential_lower
#check @run_path

theorem one_pair_complete : CompletePairs ([(left (0:Fin 1),right (0:Fin 1))]:State 1) := by
  constructor
  · intro c hc
    have h : c=(left (0:Fin 1),right (0:Fin 1)):=List.mem_singleton.mp hc
    rw [h]
    exact ⟨pair_distinct _,by simp [pairOf_left,pairOf_right]⟩
  · intro i
    have h:i=0:=Fin.eq_zero i
    subst i
    simp

theorem empty_prefix_not_complete : ¬ CompletePairs ([]:State 1) := by
  intro h
  simpa using h.2 (0:Fin 1)

theorem one_pair_upper_incompatible :
    ¬compatible ([(left (0:Fin 1),right (0:Fin 1))]:State 1) {right (0:Fin 1)} := by
  intro h
  have H:=h (left (0:Fin 1),right (0:Fin 1)) (by simp) (by simp)
  exact pair_distinct _ (Finset.mem_singleton.mp H)

theorem one_pair_lower_compatible :
    compatible ([(left (0:Fin 1),right (0:Fin 1))]:State 1) {left (0:Fin 1)} := by
  intro c hc hx
  have h : c=(left (0:Fin 1),right (0:Fin 1)):=List.mem_singleton.mp hc
  rw [h]
  simp

#print axioms prefix_feasible_iff
#print axioms reps_pair
#print axioms complete_components
#print axioms categories_card
#print axioms cat_injective
#print axioms cat_compatible
#print axioms prefix_potential_lower
#print axioms suffix_bound
#print axioms run_correct
#print axioms run_path
#print axioms restricted_full_pair_bound
#print axioms restricted_median_bound
#print axioms one_pair_complete
#print axioms empty_prefix_not_complete
#print axioms one_pair_upper_incompatible
#print axioms one_pair_lower_compatible
end MatchingCount.PairPrefix
