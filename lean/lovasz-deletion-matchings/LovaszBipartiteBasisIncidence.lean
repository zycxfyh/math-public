import LovaszBipartiteBasisSharp

namespace LovaszMin.BipartiteBasis
open Classical Relation BipartitePairing BipartiteStructure BipartiteNativeTree
open BipartiteDegrees BipartiteUpper
noncomputable section

/-- The native once-subdivision of a graph. A new vertex is literally
one unordered native edge, and its neighbors are its two endpoints. -/
def onceSub {A : Type*} (T : SimpleGraph A) : SimpleGraph (A⊕T.edgeSet) where
  Adj x y := match x,y with
    | .inl a,.inr e=>a∈e.val
    | .inr e,.inl a=>a∈e.val
    | _,_=>False
  symm := by constructor; rintro (x|x) (y|y) h <;> exact h
  loopless := by constructor; rintro (x|x) h <;> exact h

theorem onceSub_degree {A : Type*} [Fintype A] (T : SimpleGraph A) (a : A) :
    (onceSub T).degree (Sum.inl a) = T.degree a := by
  let E : (onceSub T).neighborSet (Sum.inl a) ≃ T.incidenceSet a :=
    Equiv.ofBijective (fun x=>match x with
      | ⟨.inl v,h⟩=>False.elim h
      | ⟨.inr e,h⟩=>⟨e.val,e.property,h⟩) (by
        constructor
        · rintro ⟨(x|x),hx⟩ ⟨(y|y),hy⟩ h
          · cases hx
          · cases hx
          · cases hy
          · exact Subtype.ext (congrArg Sum.inr (Subtype.ext (congrArg (fun z : T.incidenceSet a=>z.val) h)))
        · rintro ⟨e,he,hm⟩
          exact ⟨⟨.inr ⟨e,he⟩,hm⟩,rfl⟩)
  rw [←SimpleGraph.card_neighborSet_eq_degree,Fintype.card_congr E,T.card_incidenceSet_eq_degree]

/-- Every edge has exactly one oriented child, with no orientation
chosen by external computation. -/
def childEdgeEquiv {A : Type*} (T : SimpleGraph A) (R : A→A→Prop) (r : A)
    (hAdj : ∀ a b,T.Adj a b ↔ R a b ∨ R b a)
    (hno : ∀ a,¬R a r) (hpar : ∀ a b c,R a c→R b c→a=b)
    (horient : ∀ a b,R a b→¬R b a)
    (hex : ∀ b≠r,∃ a,R a b) : BipartiteFlip.Away r ≃ T.edgeSet := by
  let p (x : BipartiteFlip.Away r) := Classical.choose (hex x.val x.property)
  have hp (x : BipartiteFlip.Away r) : R (p x) x.val := Classical.choose_spec (hex x.val x.property)
  let f (x : BipartiteFlip.Away r) : T.edgeSet := ⟨s(p x,x.val),(hAdj _ _).mpr (Or.inl (hp x))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    have h : s(p x,x.val)=s(p y,y.val) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨_,hxy⟩|⟨hxy,hyx⟩
    · exact Subtype.ext hxy
    · have hx := hp x
      have hy := hp y
      rw [hxy] at hx
      rw [←hyx] at hy
      exact False.elim (horient _ _ hx hy)
  · rintro ⟨e,he⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    rcases (hAdj a b).mp he with hab|hba
    · let x : BipartiteFlip.Away r := ⟨b,fun h=>hno a (h ▸ hab)⟩
      have hpx := hpar _ _ _ (hp x) hab
      exact ⟨x,Subtype.ext (by change s(p x,b)=s(a,b); rw [hpx])⟩
    · let x : BipartiteFlip.Away r := ⟨a,fun h=>hno b (h ▸ hba)⟩
      have hpx := hpar _ _ _ (hp x) hba
      exact ⟨x,Subtype.ext (by change s(p x,a)=s(a,b); rw [hpx,Sym2.eq_swap])⟩

theorem childEdge_mem {A : Type*} (T : SimpleGraph A) (R : A→A→Prop) (r : A)
    (hAdj : ∀ a b,T.Adj a b ↔ R a b ∨ R b a)
    (hno : ∀ a,¬R a r) (hpar : ∀ a b c,R a c→R b c→a=b)
    (horient : ∀ a b,R a b→¬R b a)
    (hex : ∀ b≠r,∃ a,R a b)
    (x : BipartiteFlip.Away r) (a : A) :
    a∈(childEdgeEquiv T R r hAdj hno hpar horient hex x).val ↔ a=x.val ∨ R a x.val := by
  let p := Classical.choose (hex x.val x.property)
  have hp : R p x.val := Classical.choose_spec (hex x.val x.property)
  change a∈s(p,x.val) ↔ a=x.val ∨ R a x.val
  rw [Sym2.mem_iff]
  exact ⟨fun h=>h.elim (fun h=>Or.inr (h.symm ▸ hp)) Or.inl,
    fun h=>h.elim Or.inr (fun h=>Or.inl (hpar _ _ _ h hp))⟩

def fullTree {V I : Type*} {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) : SimpleGraph (Left w.c) :=
  undirected (BipartiteReach.TreeArc (Arc G w.r w.e0) w.r)
    (fun u h=>Nat.lt_irrefl _ (BipartiteReach.tree_rank_strict h))

theorem fullTree_isTree {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hw : TreeBasis w) : (fullTree w).IsTree := by
  apply undirected_isTree _ w.r _ (fun _=>BipartiteReach.tree_no_root_in)
      (fun _ _ _=>BipartiteReach.tree_parent_unique)
  intro u
  apply (BipartiteReach.tree_preserves_reach _ _ _).mp
  have h : u∈activeSet w := by rw [hw.1]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp h).2

def fullEdgeEquiv {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hw : TreeBasis w) :
    BipartiteFlip.Away w.r ≃ (fullTree w).edgeSet :=
  childEdgeEquiv (fullTree w) _ w.r (fun _ _=>Iff.rfl)
    (fun _=>BipartiteReach.tree_no_root_in) (fun _ _ _=>BipartiteReach.tree_parent_unique)
    (fun _ _ ha hb=>Nat.lt_asymm (BipartiteReach.tree_rank_strict ha) (BipartiteReach.tree_rank_strict hb))
    (fun u hu=>by
      have hh : u∈activeSet w := by rw [hw.1]; exact Finset.mem_univ _
      exact ⟨parentFn w u,(treeArc_iff_parent w _ u).mpr ⟨Finset.mem_erase.mpr ⟨hu,hh⟩,rfl⟩⟩)

theorem fullEdge_mem {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hw : TreeBasis w) (u : BipartiteFlip.Away w.r) (v : Left w.c) :
    v∈(fullEdgeEquiv w hw u).val ↔ v=u.val ∨ BipartiteReach.TreeArc (Arc G w.r w.e0) w.r v u.val :=
  childEdge_mem _ _ _ _ _ _ _ _ _ _

/-- Exact original native graph isomorphism to the once-subdivision
of its entire compressed tree. New vertices are in bijection with
the actual unordered tree edges. -/
def onceSub_iso {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hw : TreeBasis w) :
    onceSub (fullTree w) ≃g G := by
  let E := (fullEdgeEquiv w hw).symm.trans w.e0
  let f (x : Left w.c⊕(fullTree w).edgeSet) : V := match x with
    | .inl u=>u.val
    | .inr e=>(E e).val
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,?_⟩
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (left_ne_right a (E b) h)
    · exact False.elim (left_ne_right b (E a) h.symm)
    · exact congrArg Sum.inr (E.injective (Subtype.ext h))
  · intro v
    cases hc:w.c v
    · exact ⟨.inr (E.symm ⟨v,hc⟩),by simp [f]⟩
    · exact ⟨.inl ⟨v,hc⟩,rfl⟩
  · rintro (a|a) (b|b)
    · change G.Adj a.val b.val ↔ False
      exact iff_false_intro (fun he=>w.cross _ _ he (a.property.trans b.property.symm))
    · change G.Adj a.val (E b).val ↔ a∈b.val
      let u := (fullEdgeEquiv w hw).symm b
      have hB : (fullEdgeEquiv w hw) u=b := by simp [u]
      have he : G.Adj a.val (E b).val ↔ a=(w.e0.symm (E b)).val ∨
        BipartiteReach.TreeArc (Arc G w.r w.e0) w.r a (w.e0.symm (E b)).val :=
        (congrArg (fun H : SimpleGraph V=>H.Adj a.val (E b).val) w.graph_eq).trans
          (propext (select_adj_iff _ _ a (E b))) |>.to_iff
      have hh : w.e0.symm (E b)=u := by simp [E,u]
      rw [he,hh,←hB,fullEdge_mem]
    · change G.Adj (E a).val b.val ↔ b∈a.val
      let u := (fullEdgeEquiv w hw).symm a
      have hA : (fullEdgeEquiv w hw) u=a := by simp [u]
      have he : G.Adj b.val (E a).val ↔ b=(w.e0.symm (E a)).val ∨
        BipartiteReach.TreeArc (Arc G w.r w.e0) w.r b (w.e0.symm (E a)).val :=
        (congrArg (fun H : SimpleGraph V=>H.Adj b.val (E a).val) w.graph_eq).trans
          (propext (select_adj_iff _ _ b (E a))) |>.to_iff
      have hh : w.e0.symm (E a)=u := by simp [E,u]
      rw [G.adj_comm,he,hh,←hA,fullEdge_mem]
    · change G.Adj (E a).val (E b).val ↔ False
      exact iff_false_intro (fun he=>w.cross _ _ he ((E a).property.trans (E b).property.symm))

theorem onceSub_iso_root {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hw : TreeBasis w) (a : Left w.c) :
    onceSub_iso w hw (.inl a)=a.val := rfl

#print axioms childEdgeEquiv
#print axioms fullTree_isTree
#print axioms onceSub_degree
#print axioms onceSub_iso
end
end LovaszMin.BipartiteBasis
