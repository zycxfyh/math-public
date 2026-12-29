import WildRamseySameColour
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace WildRamseyLeafAttachment
open Classical WildRamseyOrderedBlocks WildRamseyRootedStrip WildRamseySameColour
noncomputable section
variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- The seed is the induced graph on C. Every later vertex has at most one
earlier neighbour. Zero earlier neighbours are permitted (separate forest
components); rooted tree attachments are the connected special case. -/
inductive LeafTail (G : SimpleGraph Y) (C : Finset Y) : Finset Y → Prop
  | base : LeafTail G C C
  | attach {S : Finset Y} {a : Y} :
      LeafTail G C S → a ∉ S →
      (∀ x∈S,∀ y∈S,G.Adj a x → G.Adj a y → x=y) →
      LeafTail G C (insert a S)

def Good (G : SimpleGraph Y) (F : SimpleGraph X) (T : Finset X)
    (S : Finset Y) (f : Y→X) : Prop :=
  (∀x∈S,∀y∈S,f x=f y→x=y) ∧
  (∀x∈S,f x∈T) ∧
  (∀x∈S,∀y∈S,G.Adj x y→F.Adj (f x) (f y))

theorem leaf_contains (G : SimpleGraph Y) (C S : Finset Y)
    (h : LeafTail G C S) : C⊆S := by
  induction h with
  | base => exact fun _ hx=>hx
  | attach _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

/-- The only possible added vertex cannot have two distinct seed neighbours. -/
theorem one_extra_negative (G : SimpleGraph Y) (C : Finset Y) (a : Y)
    (ha : a∉C) (u v : Y) (hu : u∈C) (hv : v∈C) (hne : u≠v)
    (hau : G.Adj a u) (hav : G.Adj a v) :
    ¬LeafTail G C (insert a C) := by
  intro h
  have hfinal : ∀ S, LeafTail G C S → S=insert a C → False := by
    intro S hh
    cases hh with
    | base =>
      intro he
      exact ha (he.symm ▸ Finset.mem_insert_self a C)
    | @attach S b hp hb hOne =>
      intro he
      have hCS := leaf_contains G C S hp
      have hbin : b∈insert a C := by rw [←he]; exact Finset.mem_insert_self _ _
      have hba : b=a := (Finset.mem_insert.mp hbin).resolve_right (fun h=>hb (hCS h))
      subst b
      exact hne (hOne u (hCS hu) v (hCS hv) hau hav)
  exact hfinal _ h rfl

/-- A one-step attachment is legal exactly when there is at most one
seed neighbour. This checks both a leaf and an isolated added vertex. -/
theorem single_attachment_iff (G : SimpleGraph Y) (C : Finset Y) (a : Y)
    (ha : a∉C) :
    LeafTail G C (insert a C) ↔
      ∀x∈C,∀y∈C,G.Adj a x→G.Adj a y→x=y := by
  constructor
  · intro h x hx y hy hax hay
    by_contra hne
    exact one_extra_negative G C a ha x y hx hy hne hax hay h
  · intro h
    exact LeafTail.attach LeafTail.base ha h

/-- An already embedded seed extends inside a nonempty induced host of
minimum degree at least the entire target order minus one. The proof follows
the already verified forest_embed's injective partial-map induction. -/
theorem extend_seed (G : SimpleGraph Y) (F : SimpleGraph X) (C S : Finset Y)
    (hS : LeafTail G C S) (T : Finset X) (hT : T.Nonempty)
    (hdeg : ∀v∈T,Fintype.card Y-1≤(T.filter (F.Adj v)).card)
    (f0 : Y→X) (hf0 : Good G F T C f0) :
    ∃ f : Y→X, Good G F T S f := by
  obtain ⟨u,hu⟩ := hT
  have hhost : Fintype.card Y≤T.card := by
    have hsub : T.filter (F.Adj u)⊆T.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(F.ne_of_adj (Finset.mem_filter.mp hx).2).symm,
        (Finset.mem_filter.mp hx).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu] at hc
    have hp := Finset.card_pos.mpr ⟨u,hu⟩
    have hd := hdeg u hu
    omega
  induction hS with
  | base => exact ⟨f0,hf0⟩
  | @attach S a prev hna hOne ih =>
    obtain ⟨f,hfi,hft,hfa⟩ := ih
    let U := S.image f
    have hSc : S.card+1≤Fintype.card Y := by
      rw [←Finset.card_insert_of_notMem hna]
      exact Finset.card_le_univ _
    have hU : U.card≤S.card := Finset.card_image_le
    have hchoose : ∃ z∈T,z∉U ∧ ∀y∈S,G.Adj a y→F.Adj z (f y) := by
      by_cases hex : ∃ y∈S,G.Adj a y
      · obtain ⟨y,hy,hay⟩ := hex
        have hyU : f y∈U := Finset.mem_image.mpr ⟨y,hy,rfl⟩
        have hsz : (U.erase (f y)).card<(T.filter (F.Adj (f y))).card := by
          rw [Finset.card_erase_of_mem hyU]
          have hd := hdeg (f y) (hft y hy)
          have hp := Finset.card_pos.mpr ⟨_,hyU⟩
          omega
        obtain ⟨z,hz,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsz
        have hzAdj : F.Adj (f y) z := (Finset.mem_filter.mp hz).2
        have hzU : z∉U := fun h=>hnot (Finset.mem_erase.mpr
          ⟨(F.ne_of_adj hzAdj).symm,h⟩)
        refine ⟨z,(Finset.mem_filter.mp hz).1,hzU,?_⟩
        intro x hx hax
        have he := hOne x hx y hy hax hay
        simpa only [he] using hzAdj.symm
      · have hsz : U.card<T.card := by omega
        obtain ⟨z,hz,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsz
        exact ⟨z,hz,hnot,fun y hy hay=>False.elim (hex ⟨y,hy,hay⟩)⟩
    obtain ⟨z,hzT,hz,hza⟩ := hchoose
    let f' (x : Y) : X := if x=a then z else f x
    have hnew : f' a=z := by simp [f']
    have hold (x : Y) (hx : x∈S) : f' x=f x := by
      have h : x≠a := fun h=>hna (h ▸ hx)
      simp [f',h]
    refine ⟨f',?_,?_,?_⟩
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
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · simpa only [hnew] using hzT
      · simpa only [hold x hx] using hft x hx
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa|hxS
      · subst x
        rcases Finset.mem_insert.mp hy with hya|hyS
        · subst y
          exact False.elim (G.irrefl hxy)
        · rw [hnew,hold y hyS]
          exact hza y hyS hxy
      · rcases Finset.mem_insert.mp hy with hya|hyS
        · subst y
          rw [hold x hxS,hnew]
          exact (hza x hxS hxy.symm).symm
        · rw [hold x hxS,hold y hyS]
          exact hfa x hxS y hyS hxy

/-- Finite low-degree peeling leaves a core of minimum degree b+1 and
orients every removed edge from the earlier removed endpoint. No actual
vertex deletion in the returned native survivor; peeled vertices isolate.
Every outgoing set has cardinality at most b. -/
theorem peel_core (F : SimpleGraph X) (b : ℕ) (S : Finset X) :
    ∃ (T : Finset X) (out : X→Finset X), T⊆S ∧
      (∀x,(out x).card≤b) ∧
      (∀x∈T,b+1≤(T.filter (F.Adj x)).card) ∧
      (∀x∈S,∀y∈S,(survive F out).Adj x y→x∈T∧y∈T) := by
  suffices h : ∀ n,∀ S : Finset X,S.card=n →
      ∃ (T : Finset X) (out : X→Finset X), T⊆S ∧
        (∀x,(out x).card≤b) ∧
        (∀x∈T,b+1≤(T.filter (F.Adj x)).card) ∧
        (∀x∈S,∀y∈S,(survive F out).Adj x y→x∈T∧y∈T) by
    exact h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hs
    by_cases hex : ∃ x∈S,(S.filter (F.Adj x)).card≤b
    · obtain ⟨a,ha,hlo⟩ := hex
      let S' := S.erase a
      have hlt : S'.card<n := by simpa [S',←hs] using Finset.card_erase_lt_of_mem ha
      obtain ⟨T,out,hTS,hout,hd,his⟩ := ih S'.card hlt S' rfl
      let out' (x : X) := if x=a then S.filter (F.Adj a) else out x
      refine ⟨T,out',hTS.trans (Finset.erase_subset _ _),?_,hd,?_⟩
      · intro x
        by_cases h : x=a
        · subst x
          simpa [out'] using hlo
        · simpa [out',h] using hout x
      · intro x hx y hy hadj
        have hxa : x≠a := by
          intro h
          subst x
          exact hadj.2.1 (by simpa [out'] using Finset.mem_filter.mpr ⟨hy,hadj.1⟩)
        have hya : y≠a := by
          intro h
          subst y
          exact hadj.2.2 (by simpa [out'] using Finset.mem_filter.mpr ⟨hx,hadj.1.symm⟩)
        have hx' : x∈S' := Finset.mem_erase.mpr ⟨hxa,hx⟩
        have hy' : y∈S' := Finset.mem_erase.mpr ⟨hya,hy⟩
        exact his x hx' y hy' ⟨hadj.1,by simpa [out',hxa] using hadj.2.1,
          by simpa [out',hya] using hadj.2.2⟩
    · refine ⟨S,fun _=>∅,(by intro x hx;exact hx),by simp,?_,?_⟩
      · intro x hx
        have hn : ¬(S.filter (F.Adj x)).card≤b := fun hh=>hex ⟨x,hx,hh⟩
        omega
      · intro x hx y hy _
        exact ⟨hx,hy⟩

/-- A G-free host becomes seed-free by a bounded outgoing edge deletion.
The no-isolated-vertex hypothesis on the nonempty seed is essential to
ensure every vertex of a seed copy lies in the retained degree core. -/
theorem sparse_leaf (G : SimpleGraph Y) (F : SimpleGraph X) (C : Finset Y)
    (hC : C.Nonempty) (hsize : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y),∃y : (C : Set Y),(G.induce (C : Set Y)).Adj x y)
    (horder : LeafTail G C Finset.univ) (hfree : ¬Embeds G F) :
    ∃ out : X→Finset X,(∀x,(out x).card≤Fintype.card Y-2) ∧
      ¬Embeds (G.induce (C : Set Y)) (survive F out) := by
  let b := Fintype.card Y-2
  obtain ⟨T,out,_,hout,hdeg,his⟩ := peel_core F b Finset.univ
  refine ⟨out,hout,?_⟩
  rintro ⟨f,hfi,hfa⟩
  have hft (x : (C : Set Y)) : f x∈T := by
    obtain ⟨y,hy⟩ := hnoIso x
    exact (his _ (Finset.mem_univ _) _ (Finset.mem_univ _) (hfa x y hy)).1
  obtain ⟨u,hu⟩ := hC
  let u' : (C : Set Y) := ⟨u,hu⟩
  let f0 (x : Y) : X := if hx:x∈C then f ⟨x,hx⟩ else f u'
  have hval (x : Y) (hx:x∈C) : f0 x=f ⟨x,hx⟩ := by simp [f0,hx]
  have hgood : Good G F T C f0 := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy h
      rw [hval x hx,hval y hy] at h
      exact congrArg Subtype.val (hfi h)
    · intro x hx
      rw [hval x hx]
      exact hft _
    · intro x hx y hy hxy
      rw [hval x hx,hval y hy]
      exact (hfa ⟨x,hx⟩ ⟨y,hy⟩ hxy).1
  have hmin (x : X) (hx:x∈T) : Fintype.card Y-1≤(T.filter (F.Adj x)).card := by
    have hh := hdeg x hx
    dsimp [b] at hh
    omega
  obtain ⟨g,hgi,hgt,hga⟩ := extend_seed G F C Finset.univ horder T
    ⟨f u',hft u'⟩ hmin f0 hgood
  exact hfree ⟨g,fun x y h=>hgi x (Finset.mem_univ _) y (Finset.mem_univ _) h,
    fun x y h=>hga x (Finset.mem_univ _) y (Finset.mem_univ _) h⟩

/-- Zero added vertices is a genuine constructor, not a positive-size
attachment assumption. -/
theorem zero_attachment (G : SimpleGraph Y) : LeafTail G Finset.univ Finset.univ :=
  LeafTail.base

#print axioms leaf_contains
#print axioms one_extra_negative
#print axioms single_attachment_iff
#print axioms extend_seed
#print axioms peel_core
#print axioms sparse_leaf
#print axioms zero_attachment
end
end WildRamseyLeafAttachment