import ForestPeel
import WildRamseyApexNeighbour

namespace WildRamseyForestIndependent
open Classical ForestPeel WildRamseyOrderedBlocks
noncomputable section
variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- Any finite target forest on m vertices embeds non-induced into a
    nonempty graph of minimum degree at least m-1.  LeafOrder is the actual
    induced forest deletion theorem, including disconnected forests. -/
theorem forest_embed (H : SimpleGraph Y) (G : SimpleGraph X) [Nonempty X]
    (ha : H.IsAcyclic)
    (hdeg : ∀v : X,Fintype.card Y-1≤(Finset.univ.filter (G.Adj v)).card) :
    Embeds H G := by
  let u : X := Classical.choice inferInstance
  have hhost : Fintype.card Y≤Fintype.card X := by
    have hsub : Finset.univ.filter (G.Adj u)⊆(Finset.univ : Finset X).erase u := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hx).2).symm,Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ] at hcard
    have hde := hdeg u
    have hpos : 0<Fintype.card X := Fintype.card_pos_iff.mpr inferInstance
    omega
  have hemb (S : Finset Y) (hS : LeafOrder H S) :
      ∃ f : Y→X,(∀x∈S,∀y∈S,f x=f y→x=y) ∧
        (∀x∈S,∀y∈S,H.Adj x y→G.Adj (f x) (f y)) := by
    induction hS with
    | empty => exact ⟨fun _=>u,by simp,by simp⟩
    | @attach S a prev hna hOne ih =>
      obtain ⟨f,hfi,hfa⟩ := ih
      let U := S.image f
      have hSc : S.card+1≤Fintype.card Y := by
        rw [←Finset.card_insert_of_notMem hna]
        exact Finset.card_le_univ _
      have hU : U.card≤S.card := Finset.card_image_le
      have hchoose : ∃ z : X,z∉U ∧ ∀ y∈S,H.Adj a y→G.Adj z (f y) := by
        by_cases hex : ∃ y∈S,H.Adj a y
        · obtain ⟨y,hy,hay⟩ := hex
          have hyU : f y∈U := Finset.mem_image.mpr ⟨y,hy,rfl⟩
          have hsz : (U.erase (f y)).card<(Finset.univ.filter (G.Adj (f y))).card := by
            rw [Finset.card_erase_of_mem hyU]
            have hd := hdeg (f y)
            have hUp : 0<U.card := Finset.card_pos.mpr ⟨_,hyU⟩
            omega
          obtain ⟨z,hz,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsz
          have hzAdj : G.Adj (f y) z := (Finset.mem_filter.mp hz).2
          have hzU : z∉U := fun h=>hnot (Finset.mem_erase.mpr
            ⟨(G.ne_of_adj hzAdj).symm,h⟩)
          refine ⟨z,hzU,?_⟩
          intro x hx hax
          have he := hOne x hx y hy hax hay
          simpa only [he] using hzAdj.symm
        · have hsz : U.card<(Finset.univ : Finset X).card := by
            rw [Finset.card_univ]
            omega
          obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsz
          exact ⟨z,hz,fun y hy hay=>False.elim (hex ⟨y,hy,hay⟩)⟩
      obtain ⟨z,hz,hza⟩ := hchoose
      let f' (x : Y) : X := if x=a then z else f x
      have hnew : f' a=z := by simp [f']
      have hold (x : Y) (hx : x∈S) : f' x=f x := by
        have h : x≠a := fun h=>hna (h ▸ hx)
        simp [f',h]
      refine ⟨f',?_,?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa|hxS
        · subst x
          rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            rfl
          · rw [hnew,hold y hyS] at hxy
            exact False.elim (hz (Finset.mem_image.mpr ⟨y,hyS,hxy.symm⟩))
        · rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            rw [hnew,hold x hxS] at hxy
            exact False.elim (hz (Finset.mem_image.mpr ⟨x,hxS,hxy⟩))
          · exact hfi x hxS y hyS (by simpa [hold x hxS,hold y hyS] using hxy)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa|hxS
        · subst x
          rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            exact False.elim (H.irrefl hxy)
          · rw [hnew,hold y hyS]
            exact hza y hyS hxy
        · rcases Finset.mem_insert.mp hy with hya|hyS
          · subst y
            rw [hnew,hold x hxS]
            exact (hza x hxS hxy.symm).symm
          · rw [hold x hxS,hold y hyS]
            exact hfa x hxS y hyS hxy
  obtain ⟨f,hfi,hfa⟩ := hemb Finset.univ (leafOrder_of_acyclic H ha _)
  exact ⟨f,fun x y h=>hfi x (Finset.mem_univ _) y (Finset.mem_univ _) h,
    fun x y h=>hfa x (Finset.mem_univ _) y (Finset.mem_univ _) h⟩

/-- Every induced nonempty subset in a forest-free host has degree≤m−2. -/
theorem forest_free_low (H : SimpleGraph Y) (G : SimpleGraph X) (ha : H.IsAcyclic)
    (hm : 2≤Fintype.card Y) (hf : ¬Embeds H G) (S : Finset X) (hs : S.Nonempty) :
    ∃ x∈S,(S.filter (G.Adj x)).card≤Fintype.card Y-2 := by
  by_contra hn
  push_neg at hn
  letI : Nonempty (S : Set X) := ⟨⟨Classical.choose hs,Classical.choose_spec hs⟩⟩
  letI : Fintype (S : Set X) := Fintype.ofFinite _
  let e : (S : Set X) ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  let G' := G.induce (S : Set X)
  have hdeg (v : (S : Set X)) : Fintype.card Y-1≤(Finset.univ.filter (G'.Adj v)).card := by
    have hmap : (Finset.univ.filter (G'.Adj v)).map e = S.filter (G.Adj v.val) := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨y.property,(Finset.mem_filter.mp hy).2⟩
      · intro h
        obtain ⟨hx,ha⟩ := Finset.mem_filter.mp h
        exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
    have hh := Finset.card_map (s:=Finset.univ.filter (G'.Adj v)) e
    rw [hmap] at hh
    have h := hn v.val v.property
    omega
  obtain ⟨f,hfi,hfa⟩ := forest_embed H G' ha hdeg
  exact hf ⟨e∘f,e.injective.comp hfi,fun x y h=>hfa x y h⟩

/-- Sharp elementary independent-set bound in forest-free graphs by
    deleting the low-degree vertex together with its current neighbours.
    This uses out-degree m−2 directly, not the weaker symmetrized 2d bound. -/
theorem forest_free_independent (H : SimpleGraph Y) (G : SimpleGraph X) (ha : H.IsAcyclic)
    (hm : 2≤Fintype.card Y) (hf : ¬Embeds H G) (S : Finset X) :
    ∃ T⊆S,S.card≤(Fintype.card Y-1)*T.card ∧
      ∀ x∈T,∀ y∈T,¬G.Adj x y := by
  let d := Fintype.card Y-1
  suffices h : ∀ k,∀ S : Finset X,S.card=k →
      ∃ T⊆S,S.card≤d*T.card ∧ ∀x∈T,∀y∈T,¬G.Adj x y by
    exact h _ S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk
    by_cases he : S=∅
    · subst S
      exact ⟨∅,by simp,by simp,by simp⟩
    · have hs := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨x,hx,hlo⟩ := forest_free_low H G ha hm hf S hs
      let D := insert x (S.filter (G.Adj x))
      let U := S\D
      have hDS : D⊆S := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact (Finset.mem_filter.mp hy).1
      have hUS : U⊆S := fun y hy=>(Finset.mem_sdiff.mp hy).1
      have hxU : x∉U := by simp [U,D]
      have hUerase : U⊆S.erase x := by
        intro y hy
        refine Finset.mem_erase.mpr ⟨?_,hUS hy⟩
        intro h
        exact hxU (h ▸ hy)
      have hlt : U.card<S.card :=
        (Finset.card_le_card hUerase).trans_lt (Finset.card_erase_lt_of_mem hx)
      obtain ⟨T,hTU,hsize,hind⟩ := ih U.card (by omega) U rfl
      have hDcount : D.card≤d := (Finset.card_insert_le _ _).trans (by dsimp [d];omega)
      have hcover : S=U∪D := by
        ext y
        simp only [U,Finset.mem_union,Finset.mem_sdiff]
        constructor
        · intro hy
          by_cases hd : y∈D
          · exact Or.inr hd
          · exact Or.inl ⟨hy,hd⟩
        · rintro (h|h)
          · exact h.1
          · exact hDS h
      have hsized : S.card≤U.card+D.card := by
        rw [hcover]
        exact Finset.card_union_le _ _
      have hxt : x∉T := fun ht=>hxU (hTU ht)
      refine ⟨insert x T,?_,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact hUS (hTU hy)
      · rw [Finset.card_insert_of_notMem hxt,Nat.mul_add,Nat.mul_one]
        omega
      · intro u hu v hv hb
        rcases Finset.mem_insert.mp hu with hux|huT
        · subst u
          rcases Finset.mem_insert.mp hv with hvx|hvT
          · subst v
            exact G.irrefl hb
          · have hvU := hTU hvT
            exact (Finset.mem_sdiff.mp hvU).2
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUS hvU,hb⟩)))
        · rcases Finset.mem_insert.mp hv with hvx|hvT
          · subst v
            have huU := hTU huT
            exact (Finset.mem_sdiff.mp huU).2
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUS huU,hb.symm⟩)))
          · exact hind u huT v hvT hb

#print axioms forest_embed
#print axioms forest_free_low
#print axioms forest_free_independent
end
end WildRamseyForestIndependent
