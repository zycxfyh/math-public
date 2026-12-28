import MatchExactOrderedTourney
import MatchExactOrderedLift
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

theorem ordered_rank2_ann0_exact {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) :
    (∃ t : OrderedTree m, OrderedCorrectZero hm t ∧ ∀ p, Legal (target (by omega : 0<m)) (some 0) p → orderedCost p t≤2*m+d-2) ∧
    ∀ t : OrderedTree m, (∀ p, Legal (target (by omega : 0<m)) (some 0) p → orderedCost p t < 2*m+d-2) → ¬OrderedCorrectZero hm t := by
  constructor
  · obtain ⟨t,hc,hcost⟩:=ordered_upper_reduction hm (orderedSecond hm d) (ordered_second_correct hm d hd.1)
    refine ⟨t,hc,?_⟩
    intro p hp
    have hh:=ordered_second_height hm d hd.1
    have hpos:0<d := by
      by_contra hn
      have he:d=0:=by omega
      have hh:=hd.1
      rw [he] at hh
      simp at hh
      omega
    have h:=hcost p hp
    omega
  · intro t hcost hc
    have hdrop : Correct (target (by omega : 0<m)) (some 0) [] (dropFirst t) := by
      intro p hp _
      rw [dropFirst_eval]
      exact (hc p hp).2
    obtain ⟨p,hp,hpCost⟩ := exact_lower_candidate hm (double_exponent hm hd) (dropFirst t) hdrop
    rw [dropFirst_cost] at hpCost
    have h:=hcost p hp
    omega

theorem ordered_rank2_ann0_m2 :
    (∃ t : OrderedTree 2, OrderedCorrectZero (by decide : 2≤2) t ∧
      ∀ p, Legal (1:Key 2) (some 0) p → orderedCost p t≤3) ∧
    ∀ t : OrderedTree 2, (∀ p, Legal (1:Key 2) (some 0) p → orderedCost p t<3) →
      ¬OrderedCorrectZero (by decide : 2≤2) t := by
  have hd : LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro e he
    have : e=0 := by omega
    subst e
    decide
  exact ordered_rank2_ann0_exact (by decide : 2≤2) hd

theorem ordered_rank2_ann0_m3 :
    (∃ t : OrderedTree 3, OrderedCorrectZero (by decide : 2≤3) t ∧
      ∀ p, Legal (1:Key 3) (some 0) p → orderedCost p t≤6) ∧
    ∀ t : OrderedTree 3, (∀ p, Legal (1:Key 3) (some 0) p → orderedCost p t<6) →
      ¬OrderedCorrectZero (by decide : 2≤3) t := by
  have hd : LeastExponent 3 2 := by
    refine ⟨by decide,?_⟩
    intro e he
    have hh : e=0∨e=1 := by omega
    rcases hh with rfl|rfl <;> decide
  exact ordered_rank2_ann0_exact (by decide : 2≤3) hd

#print axioms ordered_rank2_ann0_m2
#print axioms ordered_rank2_ann0_m3
#print axioms ordered_rank2_ann0_exact
#check ordered_rank2_ann0_exact
end MatchingCount.RankTwo.AnnZero.ExactCandidate
