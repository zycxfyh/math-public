import AuditFullPair
import AuditOrdinaryRank2
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate

def repFromOrdinary {n : Nat} : Tree n→SmallTree (2*n)
  | .leaf x => .leaf x
  | .ask a b y n => .ask a b (repFromOrdinary y) (repFromOrdinary n)

theorem repFromOrdinary_cost {n : Nat} (p : Order n) (t : Tree n) :
    repCost p (repFromOrdinary t)=actualCost p t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn=>by_cases h:p a<p b <;> simp [repFromOrdinary,repCost,actualCost,h,iy,inn]

theorem repFromOrdinary_eval {n : Nat} (p : Order n) (t : Tree n) :
    repEval p (repFromOrdinary t)=eval p t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn=>by_cases h:p a<p b <;> simp [repFromOrdinary,repEval,eval,h,iy,inn]

theorem liftOrdinary_rep {n : Nat} (t : SmallTree (2*n)) : repFromOrdinary (liftOrdinary t)=t := by
  induction t <;> simp_all [repFromOrdinary,liftOrdinary]

theorem rep_second_even_exact {n d : Nat} (hn : 2≤n) (hd : LeastExponent n d) :
    RepPathExact (by decide : 0<2) (by omega : 2≤2*n) (2*n+d-1) := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩:=ordinary_rank2_exact hn hd
  refine ⟨⟨repFromOrdinary t,?_,?_⟩,?_⟩
  · intro q hq
    rw [repFromOrdinary_eval]
    exact hc q ⟨hq,True.intro⟩ (by simp [Respects])
  · intro q hq
    rw [repFromOrdinary_cost]
    exact hcost q ⟨hq,True.intro⟩
  · intro s hcost hc
    apply hl (liftOrdinary s)
    · intro q hq
      rw [←repFromOrdinary_cost,liftOrdinary_rep]
      exact hcost q hq.1
    · intro q hq _
      rw [←repFromOrdinary_eval,liftOrdinary_rep]
      exact hc q hq.1

-- Concrete nontrivial full-pair scope k=4,r=2,m=4 (eight keys):
-- lower 5, upper 6; no exact minimax assertion.
theorem eight_key_full_pairs :
    (∃ T : Tree 4, Correct (3:Key 4) (some 2) [] T ∧
      ∀ p, Legal (3:Key 4) (some 2) p → actualCost p T≤6) ∧
    ∀ T : Tree 4, (∀ p, Legal (3:Key 4) (some 2) p → actualCost p T<5) →
      ¬Correct (3:Key 4) (some 2) [] T := by
  have hd : LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro e h
    have he:e=0:=by omega
    subst e
    decide
  exact full_pair_sandwich (by decide : 0<2) (by decide : 2*2≤4) (rep_second_even_exact (by decide : 2≤2) hd)

#check full_pair_sandwich
#print axioms full_pair_sandwich
#print axioms before_set_fixed
#print axioms full_pair_selector_upper
#print axioms full_pair_lower_reduction
#print axioms rep_second_even_exact
#print axioms eight_key_full_pairs
end MatchingCount.FullPair
