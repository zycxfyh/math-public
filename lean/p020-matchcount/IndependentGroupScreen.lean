import MatchIntervalScreen
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

theorem min_bound (n:Nat) (hn:0<n) : SelectBound n 1 (n-1) := by
  let z:Fin n:=⟨0,hn⟩
  let t:=groupMin z (Finset.univ : Finset (Fin n))
  refine ⟨by decide,by omega,t,?_ ,?_⟩
  · intro p hp
    obtain ⟨x,hx⟩:=Finite.surjective_of_injective hp z
    have H:=groupMin_spec p z Finset.univ ⟨z,Finset.mem_univ _⟩
    have HH:=H.2 x (Finset.mem_univ _)
    rw [hx] at HH
    apply Fin.ext
    have hv:(p (repEval p t)).val≤0:=HH
    change (p (repEval p t)).val=0
    omega
  · intro p hp
    simp [t,groupMin_cost]

theorem four_key_group_screen_control :
    ∃ t:MatchingCount.Tree 2, Correct (0:Key 2) none [] t ∧
      ∀ p,Legal (0:Key 2) none p → actualCost p t≤4 := by
  obtain ⟨_,_,t,ht,hcost⟩:=min_bound 2 (by decide)
  have H:SelectBound 4 1 (4-2+1+1):=
    group_screening_upper (by decide :0<1) (by decide :1≤2) (by decide :1≤4)
      (0:Fin 4) (intervalBlock (n:=4) (g:=2) 2)
      (interval_nonempty (by decide :0<2) (by decide : (2-1)*2<4))
      interval_card interval_disjoint (interval_cover (by decide :0<2) (by decide :4≤2*2))
      t ht hcost (by
        intro s hs hb
        exact selectBound_mono (min_bound s (by omega)) (by omega))
  exact bound_to_original (by decide :0<1) (by decide :1≤4) H

theorem wrong_group_negative :
    (0:Fin 4)∉candidateSet (intervalBlock (n:=4) (g:=2) 2) ({1}:Finset (Fin 2)) := by decide

#check group_screening_upper
#check linear_screening
#check bound_to_original
#print axioms restricted_inj
#print axioms liftSmall_eval
#print axioms liftSmall_cost
#print axioms bindSmall_eval
#print axioms bindSmall_cost
#print axioms partLift_eval
#print axioms partLift_cost
#print axioms selected_groups
#print axioms groupMin_spec
#print axioms collect_eval
#print axioms collect_cost
#print axioms groups_total_cost
#print axioms candidate_card
#print axioms all_top_contained
#print axioms contained_rank
#print axioms candidateFinish_spec
#print axioms group_screening_upper
#print axioms interval_cover
#print axioms linear_screening
#print axioms bound_to_original
#print axioms reverse_embedding_control
#print axioms hidden_index_negative
#print axioms four_key_group_screen_control
#print axioms wrong_group_negative
end MatchingCount.SelectionLift

