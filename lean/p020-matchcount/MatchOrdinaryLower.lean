import MatchOrdinaryAmbiguous
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate
theorem ordinary_force_prefix {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (t : Tree m) (s : Contest m) (hs : Valid s) (hshort:s.comparisons<2*m+L-2)
    (hc:Correct (target (by omega : 0<m)) none s.edges t) :
    ∃ p, Legal (target (by omega : 0<m)) none p ∧ Respects p s.edges ∧
      2*m+L-2≤s.comparisons+actualCost p t := by
  induction t generalizing s with
  | leaf x => exact False.elim (ordinary_leaf_impossible hm s.edges (ordinary_short_ambiguous hm hL s hs hshort) x hc)
  | ask a b y n iy inn =>
    let next:=certifiedStep s a b
    have hnext:=certifiedStep_sound s hs a b
    change StepSound s a b next at hnext
    obtain ⟨hv,hcount,hbranch⟩:=hnext
    by_cases hn:next.2.comparisons<2*m+L-2
    · cases hbool:next.1 with
      | false =>
        have hc' : Correct (target (by omega : 0<m)) none next.2.edges n := by
          intro p hp hpe
          have hb := hbranch p hpe
          have hno : ¬p a<p b := by intro h; have hh:=hb.2.mp h; rw [hbool] at hh; simp at hh
          simpa [eval,hno] using hc p hp hb.1
        obtain ⟨p,hp,hpe,hcost⟩:=inn next.2 hv hn hc'
        have hb:=hbranch p hpe
        have hno : ¬p a<p b := by intro h; have hh:=hb.2.mp h; rw [hbool] at hh; simp at hh
        refine ⟨p,hp,hb.1,?_⟩
        simp only [actualCost,hno,ite_false]
        omega
      | true =>
        have hc' : Correct (target (by omega : 0<m)) none next.2.edges y := by
          intro p hp hpe
          have hb:=hbranch p hpe
          have hy:=hb.2.mpr hbool
          simpa [eval,hy] using hc p hp hb.1
        obtain ⟨p,hp,hpe,hcost⟩:=iy next.2 hv hn hc'
        have hb:=hbranch p hpe
        have hy:=hb.2.mpr hbool
        refine ⟨p,hp,hb.1,?_⟩
        simp only [actualCost,hy,ite_true]
        omega
    · obtain ⟨x,y,hne,hx,hy⟩:=ordinary_short_ambiguous hm hL s hs hshort
      obtain ⟨p,hp,hpe,hans⟩:=hx
      refine ⟨p,hp,hpe,?_⟩
      simp only [actualCost]
      split <;> omega

theorem ordinary_exact_lower {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L) (t : Tree m)
    (hc : Correct (target (by omega : 0<m)) none [] t) :
    ∃ p, Legal (target (by omega : 0<m)) none p ∧ 2*m+L-2≤actualCost p t := by
  have hs : (initial m).comparisons<2*m+L-2 := by simp [initial]; omega
  obtain ⟨p,hp,_,hcost⟩:=ordinary_force_prefix hm hL t (initial m) initial_valid hs hc
  exact ⟨p,hp,by simpa [initial] using hcost⟩

#print axioms ordinary_exact_lower
end MatchingCount.RankTwo.AnnZero.ExactCandidate
