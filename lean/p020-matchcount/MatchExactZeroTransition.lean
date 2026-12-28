import MatchExactZeroClassification
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate
open scoped BigOperators

def firstAdvance {m : Nat} (s : Contest m) (w l : Key m) : Contest m :=
  {s with
    ranks := promote s.ranks w 0 (by omega)
    roots := s.roots.erase l
    weight := Function.update s.weight w (s.weight w+s.weight l)
    firstParent := Function.update s.firstParent l (some w)
    edges := (w,l)::s.edges
    comparisons := s.comparisons+1}

def extraAdvance {m : Nat} (s : Contest m) (p : Order m) (w l : Key m) : Contest m :=
  {s with ranks := p,edges := (w,l)::s.edges,extraLoser := some l::s.extraLoser,comparisons := s.comparisons+1}

def selfAdvance {m : Nat} (s : Contest m) : Contest m :=
  {s with extraLoser := none::s.extraLoser,comparisons := s.comparisons+1}

theorem initial_valid {m : Nat} : Valid (initial m) := by
  simp [Valid,initial,Respects,Undefeated,directChildren,Function.injective_id]

theorem extra_valid {m : Nat} (s : Contest m) (hs : Valid s)
    (p : Order m) (hi : Function.Injective p) (hp : Respects p s.edges)
    (w l : Key m) (hlt : p w<p l) (hl : l∉s.roots) : Valid (extraAdvance s p w l) := by
  obtain ⟨_,_,hparent,hroot,hweight,hsum,hcount,hedges⟩:=hs
  refine ⟨hi,?_,hparent,?_,hweight,hsum,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with he|he
    · subst e; exact hlt
    · exact hp e he
  · intro r hr e he
    rcases List.mem_cons.mp he with he|he
    · subst e; intro h; change l = r at h; exact hl (h.symm ▸ hr)
    · exact hroot r hr e he
  · simp only [extraAdvance,List.length_cons]
    omega
  · intro e he
    rcases List.mem_cons.mp he with he|he
    · subst e; exact Or.inr (by simp [extraAdvance])
    · rcases hedges e he with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [extraAdvance,h])

theorem self_valid {m : Nat} (s : Contest m) (hs : Valid s) : Valid (selfAdvance s) := by
  obtain ⟨hi,hp,hparent,hroot,hweight,hsum,hcount,hedges⟩:=hs
  refine ⟨hi,hp,hparent,hroot,hweight,hsum,?_,?_⟩
  · simp only [selfAdvance,List.length_cons]; omega
  · intro e he
    rcases hedges e he with h|h
    · exact Or.inl h
    · exact Or.inr (by simp [selfAdvance,h])

theorem first_children {m : Nat} (s : Contest m) (w l r : Key m) (hl : s.firstParent l=none) :
    directChildren (firstAdvance s w l) r =
      if r=w then insert l (directChildren s r) else directChildren s r := by
  ext x
  unfold directChildren firstAdvance
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx:x=l
  · subst x
    by_cases hr:r=w
    · subst r; simp [hl]
    · simp [hl,hr,Ne.symm hr]
  · by_cases hr:r=w
    · subst r; simp [Function.update_of_ne hx,hx]
    · simp [Function.update_of_ne hx,hr]

theorem first_valid {m : Nat} (s : Contest m) (hs : Valid s) (w l : Key m)
    (hw:w∈s.roots) (hl:l∈s.roots) (hne:w≠l) (hheavy:s.weight l≤s.weight w) : Valid (firstAdvance s w l) := by
  obtain ⟨hi,hp,hparent,hroot,hweight,hsum,hcount,hedges⟩:=hs
  let t:=firstAdvance s w l
  have hp0 : Respects (promote s.ranks w 0 (by omega)) s.edges := promote_root_respects s.ranks hi s.edges hp w (hroot w hw)
  have hi0:=promote_inj s.ranks hi w 0 (Nat.zero_le _)
  have hw0 : (t.ranks w).val=0 := promote_pos s.ranks w 0 (Nat.zero_le _)
  have hl0 : (t.ranks l).val≠0 := by intro he; exact hne (hi0 (Fin.ext (hw0.trans he.symm)))
  have hlt : t.ranks w<t.ranks l := by change (t.ranks w).val<(t.ranks l).val; omega
  have hlp:= (hparent l).mp hl
  refine ⟨hi0,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with he|he
    · subst e; exact hlt
    · exact hp0 e he
  · intro r
    change r∈s.roots.erase l ↔ Function.update s.firstParent l (some w) r=none
    by_cases he:r=l
    · subst r; simp
    · simp [he,Function.update_of_ne he,hparent r]
  · intro r hr e he
    have hr':r∈s.roots := (Finset.mem_erase.mp hr).2
    rcases List.mem_cons.mp he with he|he
    · subst e; exact Ne.symm (Finset.mem_erase.mp hr).1
    · exact hroot r hr' e he
  · intro r hr
    have hr':r∈s.roots := (Finset.mem_erase.mp hr).2
    by_cases hx:r=w
    · subst r
      have hd : l∉directChildren s w := by simp [directChildren,hlp]
      have hc : (directChildren t w).card=(directChildren s w).card+1 := by rw [first_children s w l w hlp,if_pos rfl,Finset.card_insert_of_notMem hd]
      change 0<Function.update s.weight w (s.weight w+s.weight l) w ∧ Function.update s.weight w (s.weight w+s.weight l) w≤2^(directChildren t w).card
      simp only [Function.update_self,hc,pow_succ]
      have h1:=hweight w hw
      omega
    · have hc:=first_children s w l r hlp
      simp [hx] at hc
      change 0<Function.update s.weight w (s.weight w+s.weight l) r ∧ Function.update s.weight w (s.weight w+s.weight l) r≤2^(directChildren t r).card
      rw [Function.update_of_ne hx,hc]
      exact hweight r hr'
  · have hwmem:w∈s.roots.erase l:=Finset.mem_erase.mpr ⟨hne,hw⟩
    have hsum1:=Finset.sum_erase_add (s:=s.roots) (f:=s.weight) hl
    have hsum2:=Finset.sum_erase_add (s:=s.roots.erase l) (f:=s.weight) hwmem
    have hsum3:=Finset.sum_erase_add (s:=s.roots.erase l) (f:=Function.update s.weight w (s.weight w+s.weight l)) hwmem
    have he : (∑ x∈(s.roots.erase l).erase w,Function.update s.weight w (s.weight w+s.weight l) x) =
      ∑ x∈(s.roots.erase l).erase w,s.weight x := by
        apply Finset.sum_congr rfl
        intro x hx
        exact Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
    rw [he,Function.update_self] at hsum3
    change (∑ x∈s.roots.erase l,Function.update s.weight w (s.weight w+s.weight l) x)=2*m
    omega
  · have hc:=Finset.card_erase_of_mem hl
    have hle : s.roots.card≤2*m := by have hh:=Finset.card_le_univ s.roots; simpa using hh
    have hpos:0<s.roots.card:=Finset.card_pos.mpr ⟨l,hl⟩
    change s.comparisons+1=2*m-(s.roots.erase l).card+s.extraLoser.length
    rw [hc]
    omega
  · intro e he
    rcases List.mem_cons.mp he with he|he
    · subst e
      left
      simp [firstAdvance]
    · have hn:e.2≠l:=hroot l hl e he
      rcases hedges e he with h|h
      · exact Or.inl (by simpa [firstAdvance,Function.update_of_ne hn] using h)
      · exact Or.inr h

#print axioms initial_valid
#print axioms first_valid
#print axioms extra_valid
#print axioms self_valid
end MatchingCount.RankTwo.AnnZero.ExactCandidate
