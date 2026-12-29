import LovaszExactFiveSeed
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction FourGenericHierarchy
  FourGenericRootReduction
noncomputable section

/-- A labeled seed is a bowtie precisely in this form: an unmarked center
adjacent to all four outer vertices, whose induced graph is a perfect
matching; each outer vertex is one of the four distinct deletion roots. -/
structure BowtieSeed (g : Graph 5) (q : Fin 4→Fin 5) where
  center : Fin 5
  mate : Fin 5 → Fin 5
  center_unmarked : center ∉ RootSet q
  outer_marked : ∀ w, w≠center → w∈RootSet q
  root_inj : Function.Injective q
  mate_noncenter : ∀ w, w≠center → mate w≠center
  mate_not_self : ∀ w, w≠center → mate w≠w
  mate_inv : ∀ w, w≠center → mate (mate w)=w
  center_edges : ∀ w, w≠center → g.adj center w=true
  outer_edges : ∀ w, w≠center → ∀ x,g.adj w x=true ↔ x=center ∨ x=mate w

theorem rich_seed_bowtie (g : Graph 5) (q : Fin 4→Fin 5)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (hh : (High g).card=1) (hr : 4≤(Resource g q).card) :
    Nonempty (BowtieSeed g q) := by
  obtain ⟨v,hv,hd⟩ := rich_seed_degrees g q ha hm hh hr
  have all_adj (w : Fin 5) (hw : w≠v) : g.adj v w=true := by
    let S := Finset.univ.filter (fun x=>g.adj v x=true)
    have hs : S⊆Finset.univ.erase v := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(adj_ne (Finset.mem_filter.mp hx).2).symm,Finset.mem_univ _⟩
    have hc : S.card=4 := by rw [←FourSmall.degree_eq_filter_card];exact hv
    have eq := Finset.eq_of_subset_of_card_le hs (by simp [hc])
    have hwS : w∈S := by rw [eq];simp [hw]
    exact (Finset.mem_filter.mp hwS).2
  have hc : v∉RootSet q := by
    intro h
    have hcap := root_cap ha hm h
    omega
  have hwMid (w : Fin 5) (hw : w≠v) : ∃ b, Mid g w b v :=
    mid_from_degree_two (hd w hw) (adj_symm (all_adj w hw))
  let p : Fin 5→Fin 5 := fun w=>if h:w≠v then Classical.choose (hwMid w h) else v
  have pmid (w : Fin 5) (hw : w≠v) : Mid g w (p w) v := by
    simpa [p,hw] using Classical.choose_spec (hwMid w hw)
  have pn (w : Fin 5) (hw : w≠v) : p w≠v := (pmid w hw).1
  have ps (w : Fin 5) (hw : w≠v) : p w≠w :=
    (adj_ne ((pmid w hw).2 _ |>.mpr (Or.inl rfl))).symm
  have inv (w : Fin 5) (hw : w≠v) : p (p w)=w := by
    have e : g.adj (p w) w=true := adj_symm ((pmid w hw).2 _ |>.mpr (Or.inl rfl))
    rcases (pmid (p w) (pn w hw)).2 w |>.mp e with h|h
    · exact h.symm
    · exact False.elim (hw h)
  have marked (w : Fin 5) (hw : w≠v) : w∈RootSet q := by
    let x := p w
    have hx : x≠v := pn w hw
    have hxw : x≠w := ps w hw
    let ms := fun i=>canonical g (q i)
    have hms : ∀ i, Matching g (marksQ q i) (ms i) := fun i=>canonical_matching (ha i)
    obtain ⟨i,hi⟩ := matched_partner_coverT hm ms hms v x (all_adj x hx)
    have hvR : marksQ q i≠some v := by
      intro h
      exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Option.some.inj h⟩)
    have hvx : ms i x=v := by
      have H := (hms i).2 v hvR
      simpa [hi] using H.2.1
    by_contra hn
    have hwr : marksQ q i≠some w := by
      intro h
      exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Option.some.inj h⟩)
    have H := (hms i).2 w hwr
    have hh := (pmid w hw).2 (ms i w) |>.mp H.2.2
    rcases hh with e|e
    · change ms i w=x at e
      have h2 := H.2.1
      rw [e,hvx] at h2
      exact hw h2.symm
    · have h2 := H.2.1
      rw [e,hi] at h2
      exact hxw h2
  have cover : Finset.univ.erase v ⊆ RootSet q := by
    intro w hw
    exact marked w (Finset.mem_erase.mp hw).1
  have card : (RootSet q).card=4 := by
    have h := Finset.card_le_card cover
    have hh : (RootSet q).card≤4 := Finset.card_image_le.trans (by simp)
    simp at h
    omega
  have inj : Function.Injective q := by
    intro i j hij
    by_contra hne
    have h := rootset_card_lt_of_repeat hne hij
    omega
  exact ⟨⟨v,p,hc,marked,inj,pn,ps,inv,all_adj,
    fun w hw x=>(pmid w hw).2 x |>.trans or_comm⟩⟩

/-- No external graph search: the four exact contractions lead to
a bowtie seed by the resource and parity invariants. -/
theorem sharp13_bowtie_seed (g : Graph 13) (q : Fin 4→Fin 13)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q)) (hh : (High g).card=5) :
    ∃ (K : Graph 5) (z : Fin 4→Fin 5), Nonempty (BowtieSeed K z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,K,z,ha5,hm5,h5,hr⟩ := sharp13_seed g q ha hm hh
  exact ⟨K,z,rich_seed_bowtie K z ha5 hm5 h5 (by omega)⟩

#print axioms rich_seed_bowtie
#print axioms sharp13_bowtie_seed
end
end LovaszMin.ExactFiveGrowth
