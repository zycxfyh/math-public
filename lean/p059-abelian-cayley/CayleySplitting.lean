import CayleyOrientation
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def splitting (D:Finset G) (e:G≃Fin (Fintype.card G)) : Finset G :=
  insert 0 (D.filter (fun x=>e x<e (-x)))

theorem splitting_inter (D:Finset G) (e:G≃Fin (Fintype.card G)) :
    splitting D e∩(-splitting D e)={0} := by
  ext x
  constructor
  · intro hx
    apply mem_singleton.mpr
    obtain ⟨ha,hb⟩:=mem_inter.mp hx
    obtain ⟨y,hy,he⟩:=mem_neg.mp hb
    by_contra hn
    have hy0:y≠0:=by intro h; subst y; exact hn (by simpa using he.symm)
    have ha':e x<e (-x):=(mem_filter.mp ((mem_insert.mp ha).resolve_left hn)).2
    have hy':e y<e (-y):=(mem_filter.mp ((mem_insert.mp hy).resolve_left hy0)).2
    have hxy:y=-x:=by rw [←he,neg_neg]
    rw [hxy,neg_neg] at hy'
    exact (not_lt_of_ge ha'.le) hy'
  · intro hx
    have E:=mem_singleton.mp hx
    subst x
    exact mem_inter.mpr ⟨mem_insert_self _ _,mem_neg.mpr ⟨0,mem_insert_self _ _,neg_zero⟩⟩

theorem splitting_union (D:Finset G) (e:G≃Fin (Fintype.card G))
    (hs:∀ x∈D,-x∈D) (hi:∀ x∈D,x≠-x) :
    splitting D e∪(-splitting D e)=insert 0 D := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_insert.mp hx with h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_filter.mp h).1)
    · obtain ⟨y,hy,rfl⟩:=mem_neg.mp hx
      rcases mem_insert.mp hy with h|h
      · simp [h]
      · exact mem_insert.mpr (Or.inr (hs _ (mem_filter.mp h).1))
  · intro hx
    rcases mem_insert.mp hx with h|h
    · subst x
      exact mem_union.mpr (Or.inl (mem_insert_self _ _))
    · have hne:e x≠e (-x):=fun H=>hi x h (e.injective H)
      rcases lt_or_gt_of_ne hne with H|H
      · exact mem_union.mpr (Or.inl (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h,H⟩))))
      · apply mem_union.mpr
        right
        exact mem_neg.mpr ⟨-x,mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hs x h,by simpa using H⟩)),neg_neg _⟩

theorem splitting_generates (D:Finset G) (e:G≃Fin (Fintype.card G))
    (hs:∀ x∈D,-x∈D) (hi:∀ x∈D,x≠-x)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) :
    AddSubgroup.closure (↑(splitting D e):Set G)=⊤ := by
  let A:=splitting D e
  have H:AddSubgroup.closure (↑D:Set G)≤AddSubgroup.closure (↑A:Set G):=by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hxD:x∈D:=hx
    have hxU:x∈A∪(-A):=by
      change x∈splitting D e∪(-splitting D e)
      rw [splitting_union D e hs hi]
      exact mem_insert.mpr (Or.inr hxD)
    rcases mem_union.mp hxU with h|h
    · exact AddSubgroup.subset_closure h
    · obtain ⟨y,hy,rfl⟩:=mem_neg.mp h
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure hy)
  rw [hg] at H
  exact top_le_iff.mp H

theorem no_involution_cayley (D:Finset G) (hzero:0∉D)
    (hs:∀ x∈D,-x∈D) (hi:∀ x∈D,x≠-x)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) :
    ∃ A:Finset G,
      (∀ x y, (y-x∈D ↔ Arrow A x y ∨ Arrow A y x) ∧ ¬(Arrow A x y ∧ Arrow A y x)) ∧
      ∀ x y, ∃ l≤steps (Fintype.card G) (D.card+1), Walk A x y l := by
  let e:=Fintype.equivFin G
  let A:=splitting D e
  have h0:0∈A:=mem_insert_self _ _
  have hI:A∩(-A)={0}:=splitting_inter D e
  have hU:A∪(-A)=insert 0 D:=splitting_union D e hs hi
  have hgen:AddSubgroup.closure (↑A:Set G)=⊤:=splitting_generates D e hs hi hg
  have H:=cayley_orientation_strict A h0 hI hgen
  have hcard:(A∪(-A)).card=D.card+1:=by rw [hU,card_insert_of_notMem hzero]
  refine ⟨A,?_ ,?_⟩
  · intro x y
    have hA:Adj A x y↔y-x∈D:=by
      unfold Adj
      rw [hU,mem_insert]
      constructor
      · rintro ⟨h,hn⟩
        exact h.resolve_left (fun H=>hn (sub_eq_zero.mp H))
      · intro h
        refine ⟨Or.inr h,?_⟩
        intro he
        apply hzero
        simpa [he] using h
    exact ⟨hA.symm.trans (H.1 x y).1,(H.1 x y).2⟩
  · simpa only [hcard] using H.2

#print axioms splitting_inter
#print axioms splitting_union
#print axioms splitting_generates
#print axioms no_involution_cayley
end AbelianCayleyBound
