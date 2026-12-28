import LovaszFourSmallGeneral

namespace LovaszMin.FourFiveUnique
open Classical FourSmallGeneral FourSmall
noncomputable section

theorem roots_injective_high5 {g : Graph 5} {q : Fin 4→Fin 5}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (hh : 3≤(High g).card) : Function.Injective q := by
  classical
  intro i j he
  by_contra hn
  have hR := rootset_card_lt_of_repeat hn he
  have hmany : 3≤(RootSet q).card := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(High g).card by omega)
    have hdeg := (Finset.mem_filter.mp hv).2
    exact hdeg.trans (degree_le_rootset ha hm v)
  have hs : High g ⊆ (RootSet q)ᶜ := by
    intro v hv
    apply Finset.mem_compl.mpr
    intro hv'
    have hdeg := (Finset.mem_filter.mp hv).2
    have hlow := root_degree_le_rootset_pred ha hm v hv'
    omega
  have hc := Finset.card_le_card hs
  have hsum := Finset.card_add_card_compl (RootSet q)
  simp only [Fintype.card_fin] at hsum
  omega


theorem all_roots_unique5 {g : Graph 5} {q : Fin 4→Fin 5}
    (hq : Function.Injective q) (hm : MinimalT g (some∘q))
    {ms : Fin 4→Fin 5→Fin 5} (hM : ∀ i, Matching g (some (q i)) (ms i))
    (hh : 3≤(High g).card) :
    ∀ i k, Matching g (some (q i)) k → k=ms i := by
  intro i k hk
  by_contra hne
  have hR : (RootSet q).card=4 := by
    rw [RootSet,Finset.card_image_of_injective _ hq]
    simp
  have hs := Finset.card_union_add_card_inter (High g) (RootSet q)
  have hu := Finset.card_le_univ (High g∪RootSet q)
  simp only [Fintype.card_fin] at hu
  have hinter : 1<(High g∩RootSet q).card := by omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hinter
  have hU := Finset.mem_inter.mp hu
  have hV := Finset.mem_inter.mp hv
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hU.2
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hV.2
  have hl' : 3≤degree g (q l) := by rw [hl];exact (Finset.mem_filter.mp hU.1).2
  have hj' : 3≤degree g (q j) := by rw [hj];exact (Finset.mem_filter.mp hV.1).2
  have hlj : l≠j := fun he=>huv (hl.symm.trans ((congrArg q he).trans hj))
  obtain ⟨s,hsi,hsh⟩ : ∃ s : Fin 4,s≠i ∧ 3≤degree g (q s) := by
    by_cases h : l=i
    · exact ⟨j,fun he=>hlj (h.trans he.symm),hj'⟩
    · exact ⟨l,h,hl'⟩
  have hsub : Finset.univ.filter (fun v=>g.adj (q s) v=true) ⊆
    ((Finset.univ.erase i).erase s).image (fun j=>ms j (q s)) := by
    intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    have hne' : q s≠v := by
      intro h
      rw [←h,g.loopless] at hadj
      contradiction
    obtain ⟨j,hforce⟩ := hm (q s) v hadj
    have hmate := forced_orientation hforce (hM j)
    have hji : j≠i := by
      intro h
      subst j
      exact not_forced_at_nonunique5 (hM i) hk (Ne.symm hne) hforce hne'
    have hjs : j≠s := by
      intro h
      subst j
      exact hne' (((hM s).1 _ rfl).symm.trans hmate)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr
      ⟨hjs,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩⟩,hmate⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [←degree_eq_filter_card] at hc
  have hs1 : s∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨hsi,Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hs1,Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  omega

#print axioms roots_injective_high5
#print axioms all_roots_unique5
end
end LovaszMin.FourFiveUnique
