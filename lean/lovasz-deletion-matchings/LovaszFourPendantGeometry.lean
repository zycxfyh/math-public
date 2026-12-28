import LovaszFourPendantPair

namespace LovaszMin.FourPendantGeometry
open Classical BasisCatalog FourPendantPair FourSmallGeneral FourSmall
noncomputable section

/-- An undeleted leaf and its neighbour can be removed as a forced pair. -/
theorem leaf_cut_spec {N : Nat} {g : Graph N} {u v p : Fin N}
    (hu : p≠u) (hv : p≠v) (hl : Leaf g u v) :
    CutPair g u v p ⟨p,hu,hv⟩ u v := by
  have he := (hl v).mpr rfl
  refine ⟨adj_ne he,he,?_ ,?_,?_⟩
  · intro x
    constructor
    · intro hx
      by_cases h:x=u
      · exact Or.inl h
      · by_cases h':x=v
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨⟨x,h,h'⟩,rfl,fun he=>hx (congrArg Subtype.val he)⟩)
    · rintro (rfl|rfl|⟨w,rfl,hw⟩)
      · exact hu.symm
      · exact hv.symm
      · exact fun he=>hw (Subtype.ext he)
  · intro w _
    exact w.property
  · intro m hm
    exact (hl _).mp ((hm.2 u (fun h=>hu (Option.some.inj h))).2.2)

/-- If the leaf itself was the deleted vertex, its degree-two neighbour
must use the other edge; deleting the leaf and its neighbour moves
that deletion to the attachment vertex. This allows root collisions. -/
theorem deleted_leaf_cut_spec {N : Nat} {g : Graph N} {u v a : Fin N}
    (hmid : Mid g v u a) (ha : a≠v) :
    CutPair g u v u ⟨a,hmid.1.symm,ha⟩ v a := by
  have he := (hmid.2 a).mpr (Or.inr rfl)
  have huv := adj_ne ((hmid.2 u).mpr (Or.inl rfl))
  refine ⟨ha.symm,he,?_ ,?_,?_⟩
  · intro x
    constructor
    · intro hx
      by_cases h:x=v
      · exact Or.inl h
      · by_cases h':x=a
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨⟨x,hx,h⟩,rfl,fun he=>h' (congrArg Subtype.val he)⟩)
    · rintro (rfl|rfl|⟨w,rfl,hw⟩)
      · exact huv
      · exact hmid.1.symm
      · exact w.property.1
  · intro w hw
    exact ⟨w.property.2,fun he=>hw (Subtype.ext he)⟩
  · intro m hm
    have h := (hm.2 v (fun he=>huv (Option.some.inj he).symm))
    rcases (hmid.2 _).mp h.2.2 with he|he
    · exact False.elim (h.1 (congrArg some he.symm))
    · exact he

theorem remove_retained_preserves_leaf {N : Nat} {g : Graph N} {u v : Fin N}
    (hl : Leaf g u v) (a b : CutV u v) : Leaf (removeEdge g a.val b.val) u v := by
  intro w
  have ha := a.property.1.symm
  have hb := b.property.1.symm
  simpa [removeEdge,ha,hb] using hl w

theorem remove_retained_preserves_mid {N : Nat} {g : Graph N} {u v c : Fin N}
    (hm : Mid g v u c) (a b : CutV u v) : Mid (removeEdge g a.val b.val) v u c := by
  refine ⟨hm.1,?_⟩
  intro w
  have ha := a.property.2.symm
  have hb := b.property.2.symm
  simpa [removeEdge,ha,hb] using hm.2 w

theorem cut_remove {N : Nat} (g : Graph N) {u v : Fin N} (a b : CutV u v) :
    cutGraph (removeEdge g a.val b.val) u v = nativeRemove (cutGraph g u v) a b := by
  ext x y
  change (removeEdge g a.val b.val).adj x.val y.val=true ↔
    g.adj x.val y.val=true ∧ ¬ ((x=a∧y=b)∨(x=b∧y=a))
  simp [removeEdge,Subtype.ext_iff]
  tauto

theorem leaf_degree {N : Nat} {g : Graph N} {u v : Fin N} (hl : Leaf g u v) :
    degree g u≤1 := by
  rw [degree_eq_filter_card]
  have h : Finset.univ.filter (fun x=>g.adj u x=true) ⊆ ({v}:Finset (Fin N)) := by
    intro x hx
    exact Finset.mem_singleton.mpr ((hl x).mp (Finset.mem_filter.mp hx).2)
  simpa using Finset.card_le_card h

theorem mid_degree {N : Nat} {g : Graph N} {u v a : Fin N} (hm : Mid g v u a) :
    degree g v≤2 := by
  rw [degree_eq_filter_card]
  have h : Finset.univ.filter (fun x=>g.adj v x=true) ⊆ ({u,a}:Finset (Fin N)) := by
    intro x hx
    simpa using (hm.2 x).mp (Finset.mem_filter.mp hx).2
  have hc := Finset.card_le_card h
  simpa [hm.1] using hc

theorem leaf_shapes {N : Nat} {g : Graph N} {q : Fin 4→Fin N}
    (hq : Function.Injective q) (hm : MinimalT g (some∘q)) {ms : Fin 4→Fin N→Fin N}
    (hM : ∀ i,Matching g (some (q i)) (ms i))
    {u v : Fin N} (hl : Leaf g u v) :
    v∉RootSet q ∧
      (u∉RootSet q ∧ Leaf g v u ∨ ∃ a : Fin N,a≠v ∧ Mid g v u a) := by
  have huv := adj_ne ((hl v).mpr rfl)
  have outside : v∉RootSet q := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hp : some (q i)≠some u := fun he=>huv ((Option.some.inj he).symm.trans hi)
    have h := (hM i).2 u hp
    have he := (hl _).mp h.2.2
    exact h.1 (congrArg some (hi.trans he.symm))
  refine ⟨outside,?_⟩
  have mate_v (i : Fin 4) (h : q i≠u) : ms i v=u := by
    have he := (hl _).mp ((hM i).2 u (fun he=>h (Option.some.inj he))).2.2
    exact mate_symm (hM i) huv he
  by_cases hroot : u∈RootSet q
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hroot
    let a := ms i v
    have hp : some (q i)≠some v := by
      intro he
      exact outside (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Option.some.inj he⟩)
    have ha : a≠v := matching_noFixed (hM i) hp
    have hau : a≠u := fun h=>((hM i).2 v hp).1 (congrArg some (hi.trans h.symm))
    refine Or.inr ⟨a,ha,⟨hau.symm,?_⟩⟩
    intro w
    constructor
    · intro he
      obtain ⟨j,hj⟩ := matched_partner_coverT hm ms hM v w he
      by_cases h:q j=u
      · have hji : j=i := hq (h.trans hi.symm)
        subst j
        exact Or.inr hj.symm
      · exact Or.inl (hj.symm.trans (mate_v j h))
    · rintro (rfl|rfl)
      · exact adj_symm ((hl v).mpr rfl)
      · exact ((hM i).2 v hp).2.2
  · refine Or.inl ⟨hroot,?_⟩
    intro w
    constructor
    · intro he
      obtain ⟨j,hj⟩ := matched_partner_coverT hm ms hM v w he
      exact hj.symm.trans (mate_v j (fun h=>hroot (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩)))
    · rintro rfl
      exact adj_symm ((hl v).mpr rfl)

#print axioms leaf_cut_spec
#print axioms deleted_leaf_cut_spec
#print axioms cut_remove
#print axioms leaf_shapes
end
end LovaszMin.FourPendantGeometry
