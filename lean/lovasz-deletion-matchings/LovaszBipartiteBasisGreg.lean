import LovaszBipartiteBasisIncidence

namespace LovaszMin.BipartiteBasis
open Classical Relation BipartitePairing BipartiteStructure BipartiteNativeTree BipartiteRankMin
noncomputable section

theorem tree_reaches {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r v : A) :
    ReflTransGen T.Adj r v := (T.reachable_iff_reflTransGen r v).mp (ht.connected r v)

theorem tree_adj_oriented {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r a b : A) :
    T.Adj a b ↔ BipartiteReach.TreeArc T.Adj r a b ∨ BipartiteReach.TreeArc T.Adj r b a := by
  let R := BipartiteReach.TreeArc T.Adj r
  let D := undirected R (fun u h=>Nat.lt_irrefl _ (BipartiteReach.tree_rank_strict h))
  have hD : D.IsTree := undirected_isTree R r _
    (fun _=>BipartiteReach.tree_no_root_in) (fun _ _ _=>BipartiteReach.tree_parent_unique)
    (fun v=>(BipartiteReach.tree_preserves_reach _ _ _).mp (tree_reaches ht r v))
  have hle : D≤T := fun _ _ h=>h.elim BipartiteReach.tree_edge (fun h=>(BipartiteReach.tree_edge h).symm)
  have hrev := (SimpleGraph.isTree_iff_minimal_connected.mp ht).2 hD.connected hle
  exact ⟨fun he=>hrev he,fun he=>hle he⟩

def treeEdgeEquiv {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A) :
    BipartiteFlip.Away r ≃ T.edgeSet :=
  childEdgeEquiv T _ r (tree_adj_oriented ht r)
    (fun _=>BipartiteReach.tree_no_root_in) (fun _ _ _=>BipartiteReach.tree_parent_unique)
    (fun _ _ ha hb=>Nat.lt_asymm (BipartiteReach.tree_rank_strict ha) (BipartiteReach.tree_rank_strict hb))
    (fun v hv=>⟨BipartiteReach.parent T.Adj r v ⟨tree_reaches ht r v,hv⟩,⟨⟨tree_reaches ht r v,hv⟩,rfl⟩⟩)

theorem treeEdge_mem {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A)
    (x : BipartiteFlip.Away r) (a : A) :
    a∈(treeEdgeEquiv ht r x).val ↔ a=x.val ∨ BipartiteReach.TreeArc T.Adj r a x.val :=
  childEdge_mem _ _ _ _ _ _ _ _ _ _

theorem tree_leaf_marked {A I : Type*} [Fintype A] {T : SimpleGraph A} (ht : T.IsTree)
    (roots : I→A) (hhi : ∀ a,Unmarked roots a→3≤T.degree a)
    (r v : A) (hv : v≠r) (hleaf : ∀ a,¬BipartiteReach.TreeArc T.Adj r v a) :
    ∃ i,roots i=v := by
  by_contra hn
  have hh := hhi v (fun i hi=>hn ⟨i,hi⟩)
  let h : ReflTransGen T.Adj r v ∧ v≠r := ⟨tree_reaches ht r v,hv⟩
  let p := BipartiteReach.parent T.Adj r v h
  have hp : BipartiteReach.TreeArc T.Adj r p v := ⟨h,rfl⟩
  have hlf : Leaf T v p := by
    intro a
    rw [tree_adj_oriented ht r]
    exact ⟨fun he=>he.elim (fun h=>False.elim (hleaf _ h))
        (fun h=>BipartiteReach.tree_parent_unique h hp),
      fun he=>Or.inr (he.symm ▸ hp)⟩
  rw [←nativeDegree_eq_mathlib,degree_leaf hlf] at hh
  omega

def sideColor {A B : Type*} : A⊕B→Bool
  | .inl _=>true
  | .inr _=>false

def sideLeft (A B : Type*) : A ≃ Left (@sideColor A B) :=
  Equiv.ofBijective (fun a=>⟨.inl a,rfl⟩) ⟨
    fun _ _ h=>Sum.inl.inj (congrArg Subtype.val h),
    by rintro ⟨(a|b),h⟩; exact ⟨a,rfl⟩; contradiction⟩

def sideRight (A B : Type*) : B ≃ Right (@sideColor A B) :=
  Equiv.ofBijective (fun b=>⟨.inr b,rfl⟩) ⟨
    fun _ _ h=>Sum.inr.inj (congrArg Subtype.val h),
    by rintro ⟨(a|b),h⟩; contradiction; exact ⟨b,rfl⟩⟩

/-- A native tree with marks including all leaves, and every unmarked
vertex of degree at least three, gives real matching basis after one
subdivision of each native edge. The graph is not constructed by a
search over possible matchings. -/
theorem greg_tree_basis {A I : Type*} [Fintype A] {T : SimpleGraph A}
    (ht : T.IsTree) (rs : I→A) (i0 : I)
    (hhi : ∀ a,Unmarked rs a→3≤T.degree a) :
    Basis (mark (onceSub T) (Sum.inl ∘ rs)) := by
  let G := onceSub T
  let c := @sideColor A T.edgeSet
  let l := sideLeft A T.edgeSet
  let b := sideRight A T.edgeSet
  let r := rs i0
  let R := l r
  let E := treeEdgeEquiv ht r
  let e0 : BipartiteFlip.Away R ≃ Right c :=
    ((l.subtypeEquiv (fun a=>by simp [R])).symm.trans E).trans b
  let D (x y : Left c) := BipartiteReach.TreeArc T.Adj r (l.symm x) (l.symm y)
  let rk (x : Left c) := BipartiteReach.rank T.Adj r (l.symm x)
  let roots (i : I) := l (rs i)
  have he0 (a : BipartiteFlip.Away r) :
      e0 ⟨l a.val,fun he=>a.property (l.injective he)⟩=b (E a) := by simp [e0,Equiv.subtypeEquiv]
  have he0' (x : T.edgeSet) :
      (e0.symm (b x)).val=l (E.symm x).val := by
    let u := E.symm x
    have hh := he0 u
    have hEq : E u=x := E.apply_symm_apply x
    rw [hEq] at hh
    exact congrArg Subtype.val (e0.injective (hh.trans (e0.apply_symm_apply _).symm)).symm
  have hgraph : G=selectGraph c R e0 D := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change False ↔ (selectGraph c R e0 D).Adj (l x).val (l y).val
        exact (iff_false_intro (fun he=>selected_cross e0 D _ _ he ((l x).property.trans (l y).property.symm))).symm
      | inr y =>
        change x∈y.val ↔ (selectGraph c R e0 D).Adj (l x).val (b y).val
        rw [select_adj_iff,he0']
        have hh := treeEdge_mem ht r (E.symm y) x
        have hy : E (E.symm y)=y := E.apply_symm_apply y
        change x∈(E (E.symm y)).val ↔ _ at hh
        rw [hy] at hh
        rw [hh]
        simp [D]
    | inr x =>
      cases y with
      | inl y =>
        change y∈x.val ↔ (selectGraph c R e0 D).Adj (b x).val (l y).val
        rw [(selectGraph c R e0 D).adj_comm,select_adj_iff,he0']
        have hh := treeEdge_mem ht r (E.symm x) y
        have hx : E (E.symm x)=x := E.apply_symm_apply x
        change y∈(E (E.symm x)).val ↔ _ at hh
        rw [hx] at hh
        rw [hh]
        simp [D]
      | inr y =>
        change False ↔ (selectGraph c R e0 D).Adj (b x).val (b y).val
        exact (iff_false_intro (fun he=>selected_cross e0 D _ _ he ((b x).property.trans (b y).property.symm))).symm
  have hRank : ∀ u v,D u v → rk u<rk v := fun _ _ h=>BipartiteReach.tree_rank_strict h
  have hno : ∀ u,¬D u R := by
    intro u h
    change BipartiteReach.TreeArc T.Adj r (l.symm u) (l.symm (l r)) at h
    rw [l.symm_apply_apply] at h
    exact BipartiteReach.tree_no_root_in h
  have hpar : ∀ u v w,D u w→D v w→u=v := fun _ _ _ h1 h2=>l.symm.injective (BipartiteReach.tree_parent_unique h1 h2)
  have hreach (i : I) : ReflTransGen D R (roots i) := by
    have h := (BipartiteReach.tree_preserves_reach _ _ _).mp (tree_reaches ht r (rs i))
    exact ReflTransGen.lift l (fun a b h=>by change BipartiteReach.TreeArc T.Adj r (l.symm (l a)) (l.symm (l b)); simpa using h) _ _ h
  have hcover : ∀ u v,D u v→∃ i,ReflTransGen D v (roots i) := by
    intro u v he
    obtain ⟨s,hs,hleaf⟩ := ranked_reaches_leaf (BipartiteReach.TreeArc T.Adj r)
      (BipartiteReach.rank T.Adj r) (fun _ _ h=>BipartiteReach.tree_rank_strict h) (l.symm v)
    have hsn : s≠r := by
      intro h
      rcases (Relation.ReflTransGen.cases_tail_iff (BipartiteReach.TreeArc T.Adj r) (l.symm v) s).mp hs with heq|⟨a,_,ha⟩
      · have hv : l.symm v=r := heq.symm.trans h
        change BipartiteReach.TreeArc T.Adj r (l.symm u) (l.symm v) at he
        rw [hv] at he
        exact BipartiteReach.tree_no_root_in he
      · exact BipartiteReach.tree_no_root_in (h ▸ ha)
    obtain ⟨i,hi⟩ := tree_leaf_marked ht rs hhi r s hsn hleaf
    refine ⟨i,?_⟩
    have hh := ReflTransGen.lift (p:=D) l
      (fun a b h=>by change BipartiteReach.TreeArc T.Adj r (l.symm (l a)) (l.symm (l b)); simpa using h) _ _ hs
    change ReflTransGen D (l (l.symm v)) (l s) at hh
    simpa [roots,hi] using hh
  have ha : Admissible (mark G (Sum.inl ∘ rs)) := by
    intro i
    have h := selected_perfect_of_reach e0 D rk hRank (hreach i)
    change NativePerfect G {Sum.inl (rs i)}
    rw [hgraph]
    exact h
  have hm : EdgeMinimal (mark G (Sum.inl ∘ rs)) := by
    have he := expansion_minimal e0 D rk hRank hno hpar roots i0 rfl hcover
    intro a b hab
    have h' : G.Adj a b := hab
    rw [hgraph] at h'
    obtain ⟨i,hi⟩ := he a b h'
    refine ⟨i,?_⟩
    intro h
    change NativePerfect (nativeRemove G a b) {Sum.inl (rs i)} at h
    rw [hgraph] at h
    exact hi h
  apply reduced_of_unmarked_left G (Sum.inl ∘ rs) c
    (fun u v h=>selected_cross e0 D _ _ ((congrArg (fun H : SimpleGraph _=>H.Adj u v) hgraph).mp h)) _ ha hm
  rintro (u|u) hc hu
  · have hh := hhi u (fun i he=>hu i (congrArg Sum.inl he))
    rw [nativeDegree_eq_mathlib]
    exact (onceSub_degree T u).symm ▸ hh
  · contradiction

#print axioms tree_adj_oriented
#print axioms greg_tree_basis
end
end LovaszMin.BipartiteBasis
