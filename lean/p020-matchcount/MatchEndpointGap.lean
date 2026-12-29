import MatchLinearTerminal
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair MatchingCount.Reversal

def endpointRank {m:Nat} (k:Key m) : Nat := min (k.val+1) (2*m-k.val)

theorem endpoint_positive {m:Nat} (k:Key m) : 0<endpointRank k := by
  have hk:=k.isLt
  unfold endpointRank
  omega

theorem endpoint_le {m:Nat} (k:Key m) : endpointRank k≤2*m := by
  have hk:=k.isLt
  unfold endpointRank
  omega

theorem endpoint_ordinary_upper {m g b:Nat} (k:Key m)
    (hg:endpointRank k≤g) (hb:0<b) (hgap:(g-1)*b<2*m) (hcap:2*m≤g*b) :
    ∃ t:Tree m,Correct k none [] t ∧ ∀ p,Legal k none p →
      actualCost p t≤2*m-g+100*g+100*(endpointRank k*b) := by
  have hj:=endpoint_positive k
  have hm:=endpoint_le k
  have H:=unconditional_interval_screen hj hg hm hb hgap hcap
  obtain ⟨t,hc,hcost⟩:=bound_to_original hj hm H
  by_cases he:k.val+1≤2*m-k.val
  · have hk:repTarget hj hm=k:=by
      apply Fin.ext
      change endpointRank k-1=k.val
      unfold endpointRank
      rw [min_eq_left he]
      omega
    exact ⟨t,hk ▸ hc,fun p hp=>hcost p (hk.symm ▸ hp)⟩
  · have hk:repTarget hj hm=revKey k:=by
      apply Fin.ext
      change endpointRank k-1=2*m-1-k.val
      unfold endpointRank
      rw [min_eq_right (le_of_not_ge he)]
      have hh:=k.isLt
      omega
    have hc' : Correct (revKey k) none [] t:=hk ▸ hc
    refine ⟨flipTree t,?_ ,?_⟩
    · simpa only [rev_twice] using correct_flip_none (revKey k) t hc'
    · intro p hp
      rw [cost_flip]
      exact hcost (revOrder p) (hk.symm ▸ legal_rev_none k p hp)

theorem endpoint_gap {m g b:Nat} (k:Key m) (hk:k.val+1<2*m)
    (hg:endpointRank k≤g) (hb:0<b) (hgap:(g-1)*b<2*m) (hcap:2*m≤g*b) :
    ∃ r:Nat,(∃ p:Order m,Legal k (some r) p) ∧
      ∀ C A:Nat,PathExact k none C → PathExact k (some r) A →
        A≤C ∧ C-A≤99*g+100*(endpointRank k*b)+2 := by
  obtain ⟨r,hfeas,hlow⟩:=MatchingCount.GeneralLower.worst_announcement_nonfull k hk
  refine ⟨r,hfeas,?_⟩
  intro C A hC hA
  obtain ⟨t,ht,hcost⟩:=endpoint_ordinary_upper k hg hb hgap hcap
  have hc:C≤2*m-g+100*g+100*(endpointRank k*b):=by
    by_contra hn
    exact hC.2 t (fun p hp=>lt_of_le_of_lt (hcost p hp) (lt_of_not_ge hn)) ht
  obtain ⟨⟨s,hs,hsc⟩,haLow⟩:=hA
  obtain ⟨p,hp,hh⟩:=hlow s hs
  have ha:2*m-2≤A:=by
    have H:=hsc p hp
    split at hh <;> omega
  have haC:A≤C:=by
    by_contra hbad
    obtain ⟨u,hu,huc⟩:=hC.1
    apply haLow u
    · intro p hp
      exact lt_of_le_of_lt (huc p ⟨hp.1,True.intro⟩) (lt_of_not_ge hbad)
    · intro p hp hcs
      exact hu p ⟨hp.1,True.intro⟩ hcs
  have hgle:g≤2*m:=by
    have H:=Nat.mul_le_mul_left (g-1) (show 1≤b by omega)
    rw [Nat.mul_one] at H
    omega
  exact ⟨haC,by omega⟩

#print axioms endpoint_ordinary_upper
#print axioms endpoint_gap
end MatchingCount.SelectionLift

