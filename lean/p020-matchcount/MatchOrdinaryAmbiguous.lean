import IndependentExactOrderedAudit
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate
open scoped BigOperators
theorem ordinary_clean_completion {m : Nat} (hm : 2≤m) (p : Order m) (hi : Function.Injective p)
    (edges : State m) (hp : Respects p edges) (r c : Key m)
    (hr : Undefeated edges r) (hc : OnlyPred edges r c) (hrc : r≠c) :
    ∃ q : Order m, Legal (target (by omega : 0<m)) none q ∧ Respects q edges ∧ q c=target (by omega : 0<m) := by
  let p0:=promote p r 0 (by omega)
  have h0i : Function.Injective p0 := promote_inj p hi r 0 _
  have hr0 : (p0 r).val=0 := promote_pos p r 0 _
  have h0 := promote_root_respects p hi edges hp r hr

  have hcv : 1≤(p0 c).val := by
    by_contra hn
    have hval : (p0 c).val=0 := by omega
    exact hrc (h0i (Fin.ext (hr0.trans hval.symm)))
  let q:=promote p0 c 1 hcv
  have qi:Function.Injective q:=promote_inj p0 h0i c 1 hcv
  have qc:(q c).val=1:=promote_pos p0 c 1 hcv
  have qr:(q r).val=0:=by unfold q; rw [promote_below p0 c 1 hcv r (by omega : (p0 r).val<1),hr0]
  have hq : Respects q edges := by
    intro e he
    by_contra hb
    have hf:=promote_flip p0 h0i c 1 hcv e.1 e.2 (h0 e he) hb
    have he1:=hc e he hf.1
    have hh:=hf.2
    rw [he1,hr0] at hh
    omega
  exact ⟨q,⟨qi,True.intro⟩,hq,Fin.ext qc⟩


def OrdinaryAmbiguous {m : Nat} (hm : 2≤m) (edges : State m) : Prop :=
  ∃ x y : Key m, x≠y ∧
    (∃ q, Legal (target (by omega : 0<m)) none q ∧ Respects q edges ∧ q x=target (by omega : 0<m)) ∧
    (∃ q, Legal (target (by omega : 0<m)) none q ∧ Respects q edges ∧ q y=target (by omega : 0<m))

theorem ordinary_clean_pred {m : Nat} (s : Contest m) (hs : Valid s) (r x : Key m)
    (hx : x∈directChildren s r \ dirty s) : OnlyPred s.edges r x := by
  have hx' := Finset.mem_sdiff.mp hx
  have hxparent := (Finset.mem_filter.mp hx'.1).2
  intro e he hxe
  have hcases:=hs.2.2.2.2.2.2.2 e he
  rw [hxe] at hcases
  rcases hcases with h|h
  · exact Option.some.inj (h.symm.trans hxparent)
  · exact False.elim (hx'.2 (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨some x,h,rfl⟩)))

theorem ordinary_short_ambiguous {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (s : Contest m) (hs : Valid s) (hshort:s.comparisons<2*m+L-2) : OrdinaryAmbiguous hm s.edges := by
  have hnon:s.roots.Nonempty := by
    by_contra hn
    have he:=Finset.not_nonempty_iff_eq_empty.mp hn
    have hsum:=hs.2.2.2.2.2.1
    rw [he,Finset.sum_empty] at hsum
    omega
  obtain ⟨r,hr⟩:=hnon
  by_cases hother:∃ t∈s.roots,t≠r
  · obtain ⟨t,ht,hne⟩:=hother
    have hroot:=hs.2.2.2.1
    exact ⟨r,t,Ne.symm hne,
      ordinary_clean_completion hm s.ranks hs.1 s.edges hs.2.1 t r (hroot t ht) (fun e he h=>False.elim (hroot r hr e he h)) hne,
      ordinary_clean_completion hm s.ranks hs.1 s.edges hs.2.1 r t (hroot r hr) (fun e he h=>False.elim (hroot t ht e he h)) (Ne.symm hne)⟩
  · have he:s.roots={r} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hn
        exact hother ⟨x,hx,hn⟩
      · rintro rfl;exact hr
    have hsum:=hs.2.2.2.2.2.1
    rw [he,Finset.sum_singleton] at hsum
    have hw:=(hs.2.2.2.2.1 r hr).2
    rw [hsum] at hw
    have hd:=exponent_lower hL hw
    have hC:=hs.2.2.2.2.2.2.1
    rw [he,Finset.card_singleton] at hC
    let clean:=directChildren s r \ dirty s
    have hsub:directChildren s r⊆clean∪dirty s:=by
      intro x hx
      by_cases hd:x∈dirty s
      · exact Finset.mem_union.mpr (Or.inr hd)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx,hd⟩))
    have hcard:=Finset.card_le_card hsub
    have hu:=Finset.card_union_le clean (dirty s)
    have hdirt:=dirty_bound s
    have htwo:2≤clean.card:=by omega
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp (by omega : 1<clean.card)
    have hnx:r≠x:=fun h=>child_not_root s hs r x (Finset.mem_sdiff.mp hx).1 (h ▸ hr)
    have hny:r≠y:=fun h=>child_not_root s hs r y (Finset.mem_sdiff.mp hy).1 (h ▸ hr)
    exact ⟨x,y,hxy,
      ordinary_clean_completion hm s.ranks hs.1 s.edges hs.2.1 r x (hs.2.2.2.1 r hr) (ordinary_clean_pred s hs r x hx) hnx,
      ordinary_clean_completion hm s.ranks hs.1 s.edges hs.2.1 r y (hs.2.2.2.1 r hr) (ordinary_clean_pred s hs r y hy) hny⟩

theorem ordinary_leaf_impossible {m : Nat} (hm : 2≤m) (edges : State m)
    (h : OrdinaryAmbiguous hm edges) (x : Key m) (hc : Correct (target (by omega : 0<m)) none edges (.leaf x)) : False := by
  obtain ⟨a,b,hne,⟨p,hp,he,ha⟩,⟨q,hq,hqe,hb⟩⟩:=h
  have hpx:=hc p hp he
  have hqx:=hc q hq hqe
  exact hne ((hp.1 (ha.trans hpx.symm)).trans (hq.1 (hqx.trans hb.symm)))
#print axioms ordinary_short_ambiguous
end MatchingCount.RankTwo.AnnZero.ExactCandidate