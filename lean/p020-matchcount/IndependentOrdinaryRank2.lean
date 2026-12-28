import AuditOrdinaryRank2
open MatchingCount MatchingCount.RankTwo MatchingCount.RankTwo.AnnZero.ExactCandidate
theorem ordinary_control_m2 : PathExact (1:Key 2) none 4 := by
  have hd : LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro e he
    have hh:e=0:=by omega
    subst e
    decide
  exact ordinary_rank2_exact (by decide : 2≤2) hd

theorem ordinary_control_m3 : PathExact (1:Key 3) none 7 := by
  have hd : LeastExponent 3 2 := by
    refine ⟨by decide,?_⟩
    intro e he
    have hh:e=0∨e=1:=by omega
    rcases hh with rfl|rfl <;> decide
  exact ordinary_rank2_exact (by decide : 2≤3) hd
#check worst_rank2_announcement_exact
#print axioms worst_rank2_announcement_exact
#print axioms ordinary_rank2_exact
#print axioms ordinary_exact_lower
#print axioms ordinary_upper
#print axioms ordinary_control_m2
#print axioms ordinary_control_m3
