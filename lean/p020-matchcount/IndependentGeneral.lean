import MatchGeneralTerminal
namespace MatchingCount.GeneralLower

theorem smallest_odd_control (t:Tree 1) (hc:Correct (0:Key 1) (some 0) [] t) :
    ∃ p, Legal (0:Key 1) (some 0) p ∧ 1≤actualCost p t :=
  odd_worst_lower (by decide :2*0+1<2*1) t hc

theorem smallest_even_control (t:Tree 2) (hc:Correct (1:Key 2) (some 0) [] t) :
    ∃ p, Legal (1:Key 2) (some 0) p ∧ 2≤actualCost p t :=
  even_worst_lower (by decide :2*0+2<2*2) t hc

theorem smallest_star_control :
    ∃ w:Key 2, ∃ cs:State 2, cs.length=2 ∧
      (∃ p:Order 2, Legal (1:Key 2) (some 0) p ∧ Respects p cs) ∧
      ∀ p:Order 2, Legal (1:Key 2) (some 0) p → Respects p cs → p w=1 := by
  obtain ⟨w,cs,hlen,hp,hout⟩:=even_star_certificate (by decide :2*0+2<2*2)
  exact ⟨w,cs,by omega,hp,hout⟩

def explicitStar : State 2 := [(0,2),(2,3)]

theorem promise_omission_negative :
    Respects (fun x:Key 2=>x) explicitStar ∧
      pairCount (fun x:Key 2=>x) (1:Key 2)=1 ∧
      (fun x:Key 2=>x) (2:Key 2) ≠ (1:Key 2) := by
  refine ⟨?_,by decide,by decide⟩
  intro c hc
  simp [explicitStar] at hc
  rcases hc with H|H <;> subst c <;> decide

#check worst_announcement_nonfull
#check even_star_certificate
#print axioms MatchingCount.GeneralCharge.charge_budget
#print axioms earlier_charged
#print axioms outside_charged
#print axioms charge_original_bound
#print axioms odd_promoted_legal
#print axioms even_promoted_legal
#print axioms odd_worst_lower
#print axioms even_worst_lower
#print axioms MatchingCount.SharpLeaf.star_output
#print axioms MatchingCount.SharpLeaf.starWord_length
#print axioms even_star_certificate
#print axioms worst_announcement_nonfull
#print axioms smallest_odd_control
#print axioms smallest_even_control
#print axioms smallest_star_control
#print axioms promise_omission_negative
end MatchingCount.GeneralLower

