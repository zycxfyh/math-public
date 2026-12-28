import LovaszFourNineThreeUniqueCycle

/- End of the exact two-unique contradiction. The two alternate
   matchings have a residual four-cycle, whose two same-parity chords
   must be the two forced edges of the other nonunique deletion. -/
namespace LovaszMin.FourNineThreeUniqueFinish
open FourNineReduction FourNineCNF FourNineUnique FourNineThreeUniqueCount FourNineThreeUniqueSizes
open FourNineThreeUniquePath FourNineThreeUniqueChord FourNineThreeUniqueResidual FourNineThreeUniqueCycle
open Classical
noncomputable section

theorem alternating_mate_opposite {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) {a b : Test} (e : Equiv.Perm W9)
    (hstart : e 0=root9 b) (hfinish : e 8=root9 a)
    (hpath : ∀ (k : ℕ) (hk : k+1<9),
      ms (if k%2=0 then a else b) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩)
    {i : Test} (hi : i=a∨i=b) {v w : W9} (hs : ms i v=w) (hn : v≠w) :
    (e.symm v).val%2≠(e.symm w).val%2 := by
  obtain ⟨x,rfl⟩ := e.surjective v
  obtain ⟨y,rfl⟩ := e.surjective w
  simp only [Equiv.symm_apply_apply]
  have inv := BasisCatalog.mate_involution (hm i)
  have forward : ∀ k : ℕ, ∀ hk : k+1<9,
      i=(if k%2=0 then a else b) → x.val=k → x.val%2≠y.val%2 := by
    intro k hk ht hx
    have he : x=⟨k,by omega⟩ := Fin.ext hx
    have he' : ms i (e x)=e ⟨k+1,hk⟩ := by rw [he,ht]; exact hpath k hk
    have hy := e.injective (hs.symm.trans he')
    have hyv := congrArg Fin.val hy
    change y.val=k+1 at hyv
    omega
  have backward : ∀ k : ℕ, ∀ hk : k+1<9,
      i=(if k%2=0 then a else b) → x.val=k+1 → x.val%2≠y.val%2 := by
    intro k hk ht hx
    have he : x=⟨k+1,hk⟩ := Fin.ext hx
    have hstep : ms i (e ⟨k,by omega⟩)=e x := by
      have h0 : ms i (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩ := by rw [ht]; exact hpath k hk
      exact h0.trans (congrArg e he.symm)
    have hback := congrArg (ms i) hstep
    rw [inv,hs] at hback
    have hy := e.injective hback
    have hyv := congrArg Fin.val hy
    change k=y.val at hyv
    omega
  rcases hi with hai|hbi
  · subst i
    have hx8 : x.val≠8 := by
      intro he
      have hex : x=8 := Fin.ext he
      rw [hex,hfinish] at hs hn
      exact hn ((hm a).1 _ rfl |>.symm.trans hs)
    by_cases hp : x.val%2=0
    · exact forward x.val (by omega) (by simp [hp]) rfl
    · exact backward (x.val-1) (by omega) (by simp [show (x.val-1)%2=0 by omega]) (by omega)
  · subst i
    have hx0 : x.val≠0 := by
      intro he
      have hex : x=0 := Fin.ext he
      rw [hex,hstart] at hs hn
      exact hn ((hm b).1 _ rfl |>.symm.trans hs)
    by_cases hp : x.val%2=0
    · exact backward (x.val-1) (by omega) (by simp [show (x.val-1)%2≠0 by omega]) (by omega)
    · exact forward x.val (by omega) (by simp [hp]) rfl

theorem opposite_edge_consecutive {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) {a b : Test}
    (ha : UniqueRoot g ms a) (hb : UniqueRoot g ms b)
    (e : Equiv.Perm W9)
    (hpath : ∀ (k : ℕ) (hk : k+1<9),
      ms (if k%2=0 then a else b) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩)
    {v w : W9} (he : g.adj v w=true)
    (hp : (e.symm v).val%2≠(e.symm w).val%2) :
    Consecutive (e.symm v) (e.symm w) := by
  let x := e.symm v
  let y := e.symm w
  have he' : g.adj (e x) (e y)=true := by simpa [x,y] using he
  have hs : x.val%2≠y.val%2 := hp
  change Consecutive x y
  by_contra hn
  unfold Consecutive at hn
  by_cases hlt : x.val<y.val
  · exact hs (original_chord_same_parity hm ha hb e hpath (show x.val+1<y.val by omega) he')
  · exact hs ((original_chord_same_parity hm ha hb e hpath
      (show y.val+1<x.val by omega) (by rwa [g.symm])).symm)

theorem cycle_chords_force_other {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2)
    {a b c d : Test} (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (ha : UniqueRoot g ms a) (hb : UniqueRoot g ms b)
    (hc : ¬UniqueRoot g ms c) (hd : ¬UniqueRoot g ms d) :
    endpoints (forceEdges g ms c) ∪ endpoints (forceEdges g ms d) =
      Finset.univ.erase (root9 c) := by
  obtain ⟨e,hstart,hfinish,hpath⟩ := unique_hamilton_coordinates hm hmin hh h2 hab ha hb
  have hcc : (forceEdges g ms c).card=2 := by
    simpa [bound,hc] using exact_force_card hm hmin hh h2 c
  have hdd : (forceEdges g ms d).card=2 := by
    simpa [bound,hd] using exact_force_card hm hmin hh h2 d
  obtain ⟨p,hp,hpne⟩ : ∃ p, Matching g (fixed9 c) p ∧ p≠ms c := by
    by_contra! hn
    exact hc hn
  let D := Diff (ms c) p
  have hexact := exact_residual_four (hm c) hp hpne hcc
  obtain ⟨C⟩ := residual_cycle (hm c) hp hpne hcc
  have hdC (v : W9) (hv : v∈D) : v≠root9 c := by
    intro he
    subst v
    exact (diff_mem.mp hv) (((hm c).1 _ rfl).trans (hp.1 _ rfl).symm)
  have forced_other {v w : W9} (hv : v∈D) (he : g.adj v w=true)
      (hs : (e.symm v).val%2=(e.symm w).val%2) : s(v,w)∈forceEdges g ms d := by
    have hmem : s(v,w)∈(decode g).edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
    obtain ⟨k,hk⟩ := (mem_fourUnion _ _).mp (native_edges_covered hmin hm hmem)
    have hkc : k≠c := by
      intro hr
      subst k
      have h1 := (forced_mate_eq (hm c) (hm c) hk).1
      have h2 := (forced_mate_eq (hm c) hp hk).1
      exact (diff_mem.mp hv) (h1.trans h2.symm)
    have hka : k≠a := by
      intro hr
      subst k
      have hs' := forced_mate_eq (hm a) (hm a) hk
      exact alternating_mate_opposite hm e hstart hfinish hpath (Or.inl rfl) hs'.1 hs'.2.1 hs
    have hkb : k≠b := by
      intro hr
      subst k
      have hs' := forced_mate_eq (hm b) (hm b) hk
      exact alternating_mate_opposite hm e hstart hfinish hpath (Or.inr rfl) hs'.1 hs'.2.1 hs
    have hall : ∀ (a b c d : Test), a≠b→a≠c→a≠d→b≠c→b≠d→c≠d→
        ∀ k : Test,k=a∨k=b∨k=c∨k=d := by decide
    have hkd : k=d := by
      rcases hall a b c d hab hac had hbc hbd hcd k with h|h|h|h
      · exact False.elim (hka h)
      · exact False.elim (hkb h)
      · exact False.elim (hkc h)
      · exact h
    rwa [hkd] at hk
  have hx : C.x∈D := by
    exact (congrArg (fun S : Finset W9=>C.x∈S) C.all).mpr (by simp)
  have hy : C.y∈D := by
    exact (congrArg (fun S : Finset W9=>C.y∈S) C.all).mpr (by simp)
  have hz : C.z∈D := by
    exact (congrArg (fun S : Finset W9=>C.z∈S) C.all).mpr (by simp)
  have hw : C.w∈D := by
    exact (congrArg (fun S : Finset W9=>C.w∈S) C.all).mpr (by simp)
  have edge_of_mate {m : W9→W9} (hM : Matching g (fixed9 c) m)
      {v w : W9} (hv : v∈D) (he : m v=w) : g.adj v w=true := by
    have h := (hM.2 v (fun hh=>(hdC v hv) (Option.some.inj hh).symm)).2.2
    simpa [he] using h
  have exy := edge_of_mate (hm c) hx C.mxy
  have eyw := edge_of_mate hp hy C.nyw
  have ewz : g.adj C.w C.z=true := by
    rw [g.symm]
    exact edge_of_mate (hm c) hz C.mzw
  have ezx : g.adj C.z C.x=true := by
    rw [g.symm]
    exact edge_of_mate hp hx C.nxz
  have hxny := fun he=>C.xny (e.symm.injective he)
  have hxnw := fun he=>C.xnw (e.symm.injective he)
  have hxnz := fun he=>C.xnz (e.symm.injective he)
  have hynw := fun he=>C.ynw (e.symm.injective he)
  have hynz := fun he=>C.ynz (e.symm.injective he)
  have hwnz := fun he=>C.znw (e.symm.injective he).symm
  have hpairs := at_least_two_same_parity hxny hxnw hxnz hynw hynz hwnz
    (opposite_edge_consecutive hm ha hb e hpath exy)
    (opposite_edge_consecutive hm ha hb e hpath eyw)
    (opposite_edge_consecutive hm ha hb e hpath ewz)
    (opposite_edge_consecutive hm ha hb e hpath ezx)
  have two_edges {v w v' w' : W9} (hv : v∈D) (hw : w∈D) (hv' : v'∈D) (hw' : w'∈D)
      (he : s(v,w)∈forceEdges g ms d) (hf : s(v',w')∈forceEdges g ms d)
      (hne : s(v,w)≠s(v',w')) : endpoints (forceEdges g ms d)⊆D := by
    have heq : ({s(v,w),s(v',w')} : Finset (Sym2 W9))=forceEdges g ms d := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        rcases (show t=s(v,w)∨t=s(v',w') from by simpa using ht) with rfl|rfl <;> assumption
      · simpa [hdd,hne]
    intro u hu
    obtain ⟨q,hq⟩ := (mem_endpoints _ _).mp hu
    rw [←heq] at hq
    rcases (show s(u,q)=s(v,w)∨s(u,q)=s(v',w') from by simpa using hq) with h|h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have hsub : endpoints (forceEdges g ms d)⊆D := by
    dsimp only at hpairs
    rcases hpairs with h|h|h|h|h|h
    · exact two_edges hx hy hy hw (forced_other hx exy h.1) (forced_other hy eyw h.2)
        (by simp [Sym2.eq_iff,C.xny,C.xnw,C.ynw])
    · exact two_edges hx hy hw hz (forced_other hx exy h.1) (forced_other hw ewz h.2)
        (by simp [Sym2.eq_iff,C.xnw,C.xnz])
    · exact two_edges hx hy hz hx (forced_other hx exy h.1) (forced_other hz ezx h.2)
        (by simp [Sym2.eq_iff,C.xnz,C.ynz])
    · exact two_edges hy hw hw hz (forced_other hy eyw h.1) (forced_other hw ewz h.2)
        (by simp [Sym2.eq_iff,C.ynw,C.ynz])
    · exact two_edges hy hw hz hx (forced_other hy eyw h.1) (forced_other hz ezx h.2)
        (by simp [Sym2.eq_iff,C.ynz,C.xny.symm])
    · exact two_edges hw hz hz hx (forced_other hw ewz h.1) (forced_other hz ezx h.2)
        (by simp [Sym2.eq_iff,C.znw.symm,C.xnw.symm])
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    change D.card≤(endpoints (forceEdges g ms d)).card
    rw [hexact.1,endpoints_force_card_two (hm d) hdd])
  rw [heq]
  exact hexact.2

theorem exactly_two_unique_impossible {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2) : False := by
  obtain ⟨a,b,hab,hu⟩ := Finset.card_eq_two.mp h2
  have hcompl : ((uniqueSet g ms)ᶜ).card=2 := by simp [Finset.card_compl,h2]
  obtain ⟨c,d,hcd,hv⟩ := Finset.card_eq_two.mp hcompl
  have ha : UniqueRoot g ms a := (Finset.mem_filter.mp (show a∈uniqueSet g ms from by rw [hu]; simp)).2
  have hb : UniqueRoot g ms b := (Finset.mem_filter.mp (show b∈uniqueSet g ms from by rw [hu]; simp)).2
  have hc : ¬ UniqueRoot g ms c := by
    have h : c∈(uniqueSet g ms)ᶜ := by rw [hv]; simp
    simpa [uniqueSet] using h
  have hd : ¬ UniqueRoot g ms d := by
    have h : d∈(uniqueSet g ms)ᶜ := by rw [hv]; simp
    simpa [uniqueSet] using h
  have hac : a≠c := fun he=>hc (he ▸ ha)
  have had : a≠d := fun he=>hd (he ▸ ha)
  have hbc : b≠c := fun he=>hc (he ▸ hb)
  have hbd : b≠d := fun he=>hd (he ▸ hb)
  have h := cycle_chords_force_other hm hmin hh h2 hab hac had hbc hbd hcd ha hb hc hd
  have h' := cycle_chords_force_other hm hmin hh h2 hab had hac hbd hbc hcd.symm ha hb hd hc
  rw [Finset.union_comm] at h'
  have he := h.symm.trans h'
  have hmem : root9 c∈Finset.univ.erase (root9 d) :=
    Finset.mem_erase.mpr ⟨(fun he=>hcd (root9_injective he)),Finset.mem_univ _⟩
  rw [←he] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

theorem at_least_three_unique9_fixed {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) : 3≤(uniqueSet g ms).card := by
  have htwo := at_least_two_unique9_fixed hm hmin hh
  by_contra hn
  exact exactly_two_unique_impossible hm hmin hh (by omega)

#print axioms alternating_mate_opposite
#print axioms opposite_edge_consecutive
#print axioms cycle_chords_force_other
#print axioms exactly_two_unique_impossible
#print axioms at_least_three_unique9_fixed
end
end LovaszMin.FourNineThreeUniqueFinish
