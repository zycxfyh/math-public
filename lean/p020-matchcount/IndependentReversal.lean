import MatchOrdinaryReversal
namespace MatchingCount.Reversal
open RankTwo RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate

theorem four_key_penultimate :
    PathExact (2:Key 2) none 4 ∧ PathExact (2:Key 2) (some 1) 4 := by
  have hd:LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro e h
    have he:e=0:=by omega
    subst e
    decide
  exact penultimate_exact_no_saving (by decide :2≤2) hd

def crossedOrder : Order 2 := fun x=> if x=1 then 2 else if x=2 then 1 else x
theorem crossed_inj : Function.Injective crossedOrder := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [crossedOrder]

theorem orientation_announcement_negative :
    Legal (1:Key 2) (some 0) crossedOrder ∧
      ¬ Legal (revKey (1:Key 2)) (some 0) (revOrder crossedOrder) := by
  refine ⟨⟨crossed_inj,by decide⟩,?_⟩
  intro h
  have HH:pairCount (revOrder crossedOrder) (revKey (1:Key 2))=1:=by decide
  have h0:=h.2
  change pairCount (revOrder crossedOrder) (revKey (1:Key 2))=0 at h0
  omega

#check path_exact_reverse
#check pen_announcement_unique
#check penultimate_exact_no_saving
#print axioms rev_twice
#print axioms eval_flip
#print axioms cost_flip
#print axioms path_exact_reverse
#print axioms pen_count
#print axioms pen_announcement_unique
#print axioms penultimate_exact_no_saving
#print axioms four_key_penultimate
#print axioms orientation_announcement_negative
end MatchingCount.Reversal

