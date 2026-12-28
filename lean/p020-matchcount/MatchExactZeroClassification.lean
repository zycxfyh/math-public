import MatchExactZeroContest
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate
open scoped BigOperators

theorem mate_unique {m : Nat} (r x : Key m) (hp : pairOf r=pairOf x) (hn : r≠x) : x=mate r := by
  have hr := pair_same r
  have hx := pair_same x
  rw [←hp] at hx
  rcases hr with he|he <;> rcases hx with hx|hx
  · exact False.elim (hn (he.trans hx.symm))
  · rw [he,mate_left]; exact hx
  · rw [he,mate_right]; exact hx
  · exact False.elim (hn (he.trans hx.symm))

theorem child_not_root {m : Nat} (s : Contest m) (hs : Valid s) (r x : Key m)
    (hx : x∈directChildren s r) : x∉s.roots := by
  intro hr
  have hp := (hs.2.2.1 x).mp hr
  have hc := (Finset.mem_filter.mp hx).2
  rw [hp] at hc
  simp at hc

theorem dirty_bound {m : Nat} (s : Contest m) : (dirty s).card≤s.extraLoser.length := dirty_card_le _

theorem one_clean_bound {m : Nat} (s : Contest m) (hs : Valid s) (r : Key m) (hr : r∈s.roots) :
    (directChildren s r).card≤(cleanChildren s r).card+s.extraLoser.length+1 := by
  have hsub : directChildren s r ⊆ cleanChildren s r ∪ dirty s ∪ {mate r} := by
    intro x hx
    by_cases hd:x∈dirty s
    · simp [hd]
    · by_cases he:pairOf r=pairOf x
      · have hn:r≠x := fun h => child_not_root s hs r x hx (h ▸ hr)
        simp [mate_unique r x he hn]
      · have hc:x∈cleanChildren s r := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hd⟩,he⟩
        simp [hc]
  have hh:=Finset.card_le_card hsub
  have hu1:=Finset.card_union_le (cleanChildren s r) (dirty s)
  have hu2:=Finset.card_union_le (cleanChildren s r ∪ dirty s) ({mate r}:Finset (Key m))
  have hd:=dirty_bound s
  simp only [Finset.card_singleton] at hu2
  omega

theorem child_disjoint {m : Nat} (s : Contest m) (r t : Key m) (hne:r≠t) :
    Disjoint (directChildren s r) (directChildren s t) := Finset.disjoint_left.mpr (by
  intro x hx ht
  have ha := (Finset.mem_filter.mp hx).2
  have hb := (Finset.mem_filter.mp ht).2
  exact hne (Option.some.inj (ha.symm.trans hb)))

def bothClean {m : Nat} (s : Contest m) (r t : Key m) : Finset (Key m) := (directChildren s r ∪ directChildren s t) \ dirty s

theorem both_clean_bound {m : Nat} (s : Contest m) (r t : Key m) (hne:r≠t) :
    (directChildren s r).card+(directChildren s t).card≤(bothClean s r t).card+s.extraLoser.length := by
  have hsub:(directChildren s r ∪ directChildren s t)⊆bothClean s r t ∪ dirty s := by
    intro x hx
    by_cases h:x∈dirty s
    · simp [h]
    · have hh : x∈bothClean s r t := Finset.mem_sdiff.mpr ⟨hx,h⟩
      simp [hh]
  have hu:=Finset.card_union_of_disjoint (child_disjoint s r t hne)
  have hc:=Finset.card_le_card hsub
  have hb:=Finset.card_union_le (bothClean s r t) (dirty s)
  have hd:=dirty_bound s
  omega

theorem both_clean_pred {m : Nat} (s : Contest m) (hs : Valid s) (r t x : Key m) (hr:r∈s.roots) (ht:t∈s.roots) (hne:r≠t) (hp:pairOf r=pairOf t)
    (hx:x∈bothClean s r t) :
    let owner:=if x∈directChildren s r then r else t
    Undefeated s.edges owner ∧ OnlyPred s.edges owner x ∧ pairOf owner≠pairOf x := by
  have hx' := Finset.mem_sdiff.mp hx
  have hund:=hs.2.2.2.1
  by_cases h:x∈directChildren s r
  · simp only [h,ite_true]
    have hnr:r≠x:=fun he=>child_not_root s hs r x h (he ▸ hr)
    have hpne:pairOf r≠pairOf x:=by
      intro he
      have hxt:=mate_unique r x he hnr
      have htt:=mate_unique r t hp hne
      exact child_not_root s hs r x h (by rw [hxt,←htt]; exact ht)
    have hc : x∈cleanChildren s r := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h,hx'.2⟩,hpne⟩
    exact ⟨hund r hr,clean_only_pred hs r x hc,hpne⟩
  · simp only [h,ite_false]
    have hh:x∈directChildren s t := (Finset.mem_union.mp hx'.1).resolve_left h
    have hnt:t≠x:=fun he=>child_not_root s hs t x hh (he ▸ ht)
    have hpne:pairOf t≠pairOf x:=by
      intro he
      have hxr:=mate_unique t x he hnt
      have hrr:=mate_unique t r hp.symm (Ne.symm hne)
      exact child_not_root s hs t x hh (by rw [hxr,←hrr]; exact hr)
    have hc : x∈cleanChildren s t := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh,hx'.2⟩,hpne⟩
    exact ⟨hund t ht,clean_only_pred hs t x hc,hpne⟩

theorem single_root_certificate {m : Nat} (s : Contest m) (hs : Valid s) (r : Key m) (he : s.roots={r}) :
    PrefixCertificate s.edges s.comparisons := by
  have hr : r∈s.roots := by simp [he]
  have hweight := (hs.2.2.2.2.1 r hr).2
  have hsum := hs.2.2.2.2.2.1
  rw [he,Finset.sum_singleton] at hsum
  rw [hsum] at hweight
  have hC := hs.2.2.2.2.2.2.1
  rw [he,Finset.card_singleton] at hC
  exact .single r _ _ (cleanChildren s r) (hs.2.2.2.1 r hr) hweight hC (one_clean_bound s hs r hr)
    (fun x hx=>⟨clean_only_pred hs r x hx,(Finset.mem_filter.mp hx).2⟩)

theorem mate_roots_certificate {m : Nat} (s : Contest m) (hs : Valid s) (r t : Key m) (hne:r≠t) (hp:pairOf r=pairOf t) (he : s.roots={r,t}) :
    PrefixCertificate s.edges s.comparisons := by
  have hr : r∈s.roots := by simp [he]
  have ht : t∈s.roots := by simp [he]
  have ha := hs.2.2.2.2.1 r hr
  have hb := hs.2.2.2.2.1 t ht
  have hsum := hs.2.2.2.2.2.1
  rw [he] at hsum
  simp [hne] at hsum
  have hC := hs.2.2.2.2.2.2.1
  rw [he] at hC
  simp [hne] at hC
  exact .mates (s.weight r) (s.weight t) _ _ _ (bothClean s r t) (fun x=>if x∈directChildren s r then r else t)
    ha.1 hb.1 hsum ha.2 hb.2 hC (both_clean_bound s r t hne) (fun x hx=>both_clean_pred s hs r t x hr ht hne hp hx)

theorem prefix_certificate {m : Nat} (hm : 2≤m) (s : Contest m) (hs : Valid s) :
    PrefixCertificate s.edges s.comparisons := by
  have hnon : s.roots.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hsum := hs.2.2.2.2.2.1
    rw [he,Finset.sum_empty] at hsum
    omega
  obtain ⟨r,hr⟩:=hnon
  by_cases hd : ∃ t∈s.roots,pairOf r≠pairOf t
  · obtain ⟨t,ht,hne⟩:=hd
    exact .different r t (hs.2.2.2.1 r hr) (hs.2.2.2.1 t ht) hne
  · by_cases ht : mate r∈s.roots
    · have hne : r≠mate r := by
        rcases pair_same r with he|he
        · rw [he,mate_left]; exact pair_distinct _
        · rw [he,mate_right]; exact Ne.symm (pair_distinct _)
      have hp : pairOf r=pairOf (mate r) := by
        rcases pair_same r with he|he
        · rw [he,mate_left,pairOf_left,pairOf_right]
        · rw [he,mate_right,pairOf_left,pairOf_right]
      have he : s.roots={r,mate r} := by
        ext x
        simp only [Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hx0:r=x
          · exact Or.inl hx0.symm
          · right; exact mate_unique r x (by by_contra hn; exact hd ⟨x,hx,hn⟩) hx0
        · rintro (rfl|rfl) <;> assumption
      exact mate_roots_certificate s hs r (mate r) hne hp he
    · have he : s.roots={r} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have hx' := mate_unique r x (by by_contra hn; exact hd ⟨x,hx,hn⟩) (Ne.symm hne)
          exact ht (hx' ▸ hx)
        · rintro rfl; exact hr
      exact single_root_certificate s hs r he
#print axioms prefix_certificate
end MatchingCount.RankTwo.AnnZero.ExactCandidate
