import WildRamseyRichExtension

namespace WildRamseyOrderedBlocks
open Classical WildRamseyRootedStrip WildRamseyRichExtension
noncomputable section
variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- Exact graph construction on a fixed native vertex type. Begin with a
    singleton. A subsequent nonempty block adds at most t new vertices
    with every edge into the old vertices incident to one old root.
    No induced-embedding requirement is imposed. Missing edges inside the
    new block or from its root are permitted. -/
inductive Ordered (G : SimpleGraph Y) (t : ℕ) : Finset Y → Prop
  | singleton (v : Y) : Ordered G t {v}
  | attach {S C : Finset Y} (root : Y) :
      Ordered G t S → root ∈ S → Disjoint S C → C.Nonempty → C.card ≤ t →
      (∀ x∈S,∀ y∈C,G.Adj x y → x=root) → Ordered G t (S∪C)

def Embeds (H : SimpleGraph Y) (G : SimpleGraph X) : Prop :=
  ∃ f : Y→X,Function.Injective f ∧ ∀x y,H.Adj x y → G.Adj (f x) (f y)

def PartialGood (H : SimpleGraph Y) (G : SimpleGraph X)
    (out : X→Finset X) (t : ℕ) (S : Finset Y) (f : Y→X) : Prop :=
  (∀x∈S,∀y∈S,f x=f y → x=y) ∧
  (∀ x∈S,f x∈support G out t) ∧
  (∀x∈S,∀y∈S,H.Adj x y → (survive G out).Adj (f x) (f y))

/-- Embed the ordered block graph by actual finite injective maps; each
    already assigned point remains in the support of the surviving graph.
    Disjoint fresh blocks enforce injectivity and the one-root condition
    accounts for every edge between the old and new vertices. -/
theorem partial_embedding (H : SimpleGraph Y) (G : SimpleGraph X) (out : X→Finset X)
    (t s : ℕ) (u : X) (hu : u∈support G out t)
    (hr : ∀v∈support G out t,Rich G out t s v)
    (S : Finset Y) (hS : Ordered H t S) (hsize : S.card≤s) :
    ∃ f : Y→X,PartialGood H G out t S f := by
  induction hS with
  | singleton v =>
    refine ⟨fun _=>u,?_,?_,?_⟩
    · intro x hx y hy _
      have hxv := Finset.mem_singleton.mp hx
      have hyv := Finset.mem_singleton.mp hy
      exact hxv.trans hyv.symm
    · intro x hx
      exact hu
    · intro x hx y hy hxy
      have he := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
      subst y
      exact False.elim (H.irrefl hxy)
  | @attach S C root hOld hroot hd hCn hCt hCross ih =>
    have hCpos := Finset.card_pos.mpr hCn
    have hsum : S.card+C.card≤s := by
      rw [←Finset.card_union_of_disjoint hd]
      exact hsize
    have hSlt : S.card<s := by omega
    obtain ⟨f,hfi,hfs,hfa⟩ := ih (by omega)
    let B := S.image f
    have hB : B.card<s := Finset.card_image_le.trans_lt hSlt
    obtain ⟨D,hD,hBD,hDs⟩ :=
      fresh_block G out t s C.card (f root) (hr (f root) (hfs root hroot)) B hB hCt
    have heq : Fintype.card {y : Y // y∈C}=Fintype.card {z : X // z∈D} := by
      simp only [Fintype.card_coe]
      exact hD.1.symm
    let e := Fintype.equivOfCardEq heq
    let f' (y : Y) : X := if hy:y∈C then (e ⟨y,hy⟩).val else f y
    have hOldEq (y : Y) (hy : y∈S) : f' y=f y := by
      have hn : y∉C := fun hh=>(Finset.disjoint_left.mp hd) hy hh
      simp [f',hn]
    have hNewEq (y : Y) (hy : y∈C) : f' y=(e ⟨y,hy⟩).val := by simp [f',hy]
    have hNew (y : Y) (hy : y∈C) : f' y∈D := by
      rw [hNewEq y hy]
      exact (e ⟨y,hy⟩).property
    have hOldB (y : Y) (hy : y∈S) : f' y∈B := by
      rw [hOldEq y hy]
      exact Finset.mem_image.mpr ⟨y,hy,rfl⟩
    have hNoCross (x y : Y) (hx : x∈S) (hy : y∈C) (he : f' x=f' y) : False :=
      (Finset.disjoint_left.mp hBD) (hNew y hy) (he ▸ hOldB x hx)
    refine ⟨f',?_,?_,?_⟩
    · intro x hx y hy he
      rcases Finset.mem_union.mp hx with hxS|hxC
      · rcases Finset.mem_union.mp hy with hyS|hyC
        · exact hfi x hxS y hyS (by simpa [hOldEq x hxS,hOldEq y hyS] using he)
        · exact False.elim (hNoCross x y hxS hyC he)
      · rcases Finset.mem_union.mp hy with hyS|hyC
        · exact False.elim (hNoCross y x hyS hxC he.symm)
        · have hh : e ⟨x,hxC⟩=e ⟨y,hyC⟩ :=
            Subtype.ext (by simpa [hNewEq x hxC,hNewEq y hyC] using he)
          exact congrArg Subtype.val (e.injective hh)
    · intro x hx
      rcases Finset.mem_union.mp hx with hxS|hxC
      · rw [hOldEq x hxS]
        exact hfs x hxS
      · exact hDs _ (hNew x hxC)
    · intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxS|hxC
      · rcases Finset.mem_union.mp hy with hyS|hyC
        · rw [hOldEq x hxS,hOldEq y hyS]
          exact hfa x hxS y hyS hxy
        · have he := hCross x hxS y hyC hxy
          rw [hOldEq x hxS,he]
          exact hD.2.2.1 _ (hNew y hyC)
      · rcases Finset.mem_union.mp hy with hyS|hyC
        · have he := hCross y hyS x hxC hxy.symm
          rw [hOldEq y hyS,he]
          exact (hD.2.2.1 _ (hNew x hxC)).symm
        · apply hD.2.2.2 _ (hNew x hxC) _ (hNew y hyC)
          intro h
          have hh : e ⟨x,hxC⟩=e ⟨y,hyC⟩ :=
            Subtype.ext (by simpa [hNewEq x hxC,hNewEq y hyC] using h)
          have hh' := congrArg Subtype.val (e.injective hh)
          exact H.ne_of_adj hxy hh'

/-- Exact sparse-deletion theorem for the explicit ordered block class.
    If the original native graph excludes a (non-induced) copy of H, there
    is a bounded orientation whose deletion leaves no rooted clique.
    General block-cut-tree characterization is not assumed here. -/
theorem sparse_delete_ordered (H : SimpleGraph Y) (G : SimpleGraph X)
    (t : ℕ) (ht : 0<t) (ho : Ordered H t Finset.univ) (hf : ¬Embeds H G) :
    ∃ out : X→Finset X,Bounded out t (Fintype.card Y) ∧
      ∀ v : X,v∉support G out t := by
  obtain ⟨out,hb,hr⟩ := strip G t (Fintype.card Y) ht
  refine ⟨out,hb,?_⟩
  intro v hv
  obtain ⟨f,hfi,_,hfa⟩ :=
    partial_embedding H G out t (Fintype.card Y) v hv hr Finset.univ ho (by simp)
  exact hf ⟨f,fun x y h=>hfi x (Finset.mem_univ _) y (Finset.mem_univ _) h,
    fun x y h=>(hfa x (Finset.mem_univ _) y (Finset.mem_univ _) h).1⟩

#print axioms partial_embedding
#print axioms sparse_delete_ordered
#check sparse_delete_ordered
end
end WildRamseyOrderedBlocks
