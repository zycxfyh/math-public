import LovaszBipartiteBasisClassify

namespace LovaszMin.BipartiteBasis
open Classical Relation BipartitePairing BipartiteStructure
open BipartiteDegrees BipartiteUpper BipartiteLower BipartiteSharp
open LovaszBipartiteTreeCount
noncomputable section

theorem root_positive_of_card {V I : Type*} [Fintype V] {G : SimpleGraph V}
    {roots : I→V} {i0 : I} (w : OriginalTree G roots i0)
    (hcard : 2≤(activeSet w).card) :
    0<childDegree (activeSet w) w.r (parentFn w) w.r := by
  by_contra hn
  have hr : w.r∈activeSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
  have hp : 0<((activeSet w).erase w.r).card := by rw [Finset.card_erase_of_mem hr]; omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
  have ht := (BipartiteReach.tree_preserves_reach _ _ _).mp (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
  have hno : ∀ v, ¬BipartiteReach.TreeArc (Arc G w.r w.e0) w.r w.r v := by
    intro v he
    have hmem : v∈((activeSet w).erase w.r).filter (fun x=>parentFn w x=w.r) :=
      Finset.mem_filter.mpr ((treeArc_iff_parent w w.r v).mp he)
    exact hn (Finset.card_pos.mpr ⟨v,hmem⟩)
  exact (Finset.mem_erase.mp hu).1 ((Relation.reflTransGen_iff_eq hno).mp ht)

theorem high_disjoint_leaves {A : Type*} [DecidableEq A] (S : Finset A) (r : A) (d : A→Nat) :
    Disjoint (highSet S r d) (leafSet S d) := by
  rw [Finset.disjoint_left]
  intro u hu hl
  have hhi := (Finset.mem_filter.mp hu).2
  have hlo := (Finset.mem_filter.mp hl).2
  unfold High at hhi
  split at hhi <;> omega

theorem maximal_shape_of_sharp {V I : Type*} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {roots : I→V} {i0 : I} (w : OriginalTree G roots i0)
    (hd : 2≤(markerSet w).card)
    (hq : Fintype.card (Left w.c)=2*(markerSet w).card-2)
    (hh : (highSet (activeSet w) w.r (childDegree (activeSet w) w.r (parentFn w))).card=
      (markerSet w).card-2) : TreeBasis w := by
  let S:=activeSet w
  let X:=markerSet w
  let d:=childDegree S w.r (parentFn w)
  let H:=highSet S w.r d
  let L:=leafSet S d
  have hXS : X⊆S := marker_subset_active w
  have hS : X.card≤S.card := Finset.card_le_card hXS
  have hqS : S.card≤Fintype.card (Left w.c) := Finset.card_le_univ _
  have hrX : w.r∈X := Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,Subtype.ext w.r_is_root.symm⟩
  have hrS := hXS hrX
  have hrpos : 0<d w.r := root_positive_of_card w (by change 2≤S.card; change 2≤X.card at hd; omega)
  have hsum := child_sum S w.r (parentFn w) hrS (tree_parent_mem w)
  have hLeaf := leaf_inner_bound S w.r d hrS hrpos hsum
  change H.card=X.card-2 at hh
  change H.card+1≤L.card ∧ 2*H.card+2≤S.card at hLeaf
  change Fintype.card (Left w.c)=2*X.card-2 at hq
  change 2≤X.card at hd
  have hfull : S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ,hq]; omega)
  have hrootNotLeaf : w.r∉L := fun h=>(Finset.mem_filter.mp h).2 hrpos
  have hLX : insert w.r L⊆X := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hrX
    · obtain ⟨hvs,hn⟩ := Finset.mem_filter.mp hv
      have hne : v≠w.r := fun he=>hrootNotLeaf (he ▸ hv)
      have hz : d v=0 := by change ¬0<d v at hn; omega
      obtain ⟨i,hi⟩ := zero_children_leaf w v hvs hne hz
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext hi⟩
  have hcardLX := Finset.card_le_card hLX
  rw [Finset.card_insert_of_notMem hrootNotLeaf] at hcardLX
  have heX : insert w.r L=X := Finset.eq_of_subset_of_card_le hLX (by
    rw [Finset.card_insert_of_notMem hrootNotLeaf]; omega)
  have hrootNotHigh : ¬High w.r d w.r := by
    intro h
    have hmass := degree_mass S w.r d hrS
    rw [hsum,ite_eq_left h] at hmass
    have hpart := Finset.card_filter_add_card_filter_not (s:=S) (fun v=>0<d v)
    change (innerSet S d).card+L.card=S.card at hpart
    change (innerSet S d).card+H.card+1≤S.card-1 at hmass
    rw [hfull,Finset.card_univ,hq] at hpart hmass
    omega
  have hdis : Disjoint X H := by
    rw [←heX,Finset.disjoint_left]
    intro v hv hh'
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hrootNotHigh (Finset.mem_filter.mp hh').2
    · exact Finset.disjoint_left.mp (high_disjoint_leaves S w.r d) hh' hv
  have hXH : X∪H=S := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hXS (Finset.filter_subset _ _))
    change S.card≤(X∪H).card
    rw [Finset.card_union_of_disjoint hdis,hfull,Finset.card_univ,hq]
    omega
  refine ⟨hfull,?_⟩
  intro u hu
  have huX := (marked_iff w u).mpr hu
  have huH : u∈H := by
    have h : u∈X∪H := by rw [hXH,hfull]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp h).resolve_left huX
  have hhi := (Finset.mem_filter.mp huH).2
  change High w.r d u at hhi
  rw [original_left_degree w u]
  change 3≤d u+(if u=w.r then 0 else 1)
  unfold High at hhi
  by_cases he:u=w.r <;> simp [he] at hhi ⊢ <;> omega

/-- Sharp actual basis order, attained on an explicit native finite sum
type. This reuses the previous actual extremal matching construction;
no additional finite graph enumeration. -/
theorem maximal_basis_exists (d : Nat) (hd : 0<d) :
    ∃ (V : Type) (f : Fintype V) (G : SimpleGraph V) (roots : Fin d→V),
      Function.Injective roots ∧ NativeBipartite G ∧
      @Basis (Fin d) (mark G roots) ∧
      @Fintype.card V f = if d=1 then 1 else 4*d-5 := by
  classical
  let q := if d=1 then 1 else 2*d-2
  have hq : 0<q := by dsimp [q]; split <;> omega
  have hdq : d≤q := by dsimp [q]; split <;> omega
  let V := Vertices (zeroFin q hq)
  obtain ⟨G,rs,hinj,hb,ha,hm,hcount⟩ := sharp_distinct_roots q d hq hd hdq
  let i0 : Fin d := ⟨0,hd⟩
  obtain ⟨w⟩ := original_tree G rs i0 hb ha hm
  have hcard : Fintype.card V=2*q-1 := by
    have hh := vertices_card (zeroFin q hq)
    rw [Fintype.card_fin] at hh
    have hdec : (instDecidableEqFin q : DecidableEq (Fin q))=Classical.decEq (Fin q) := Subsingleton.elim _ _
    rw [hdec]
    exact hh
  have hmarked : (markerSet w).card=d := by
    have hh := markerSet_card w
    have hcc := Finset.card_image_of_injective (Finset.univ : Finset (Fin d)) hinj
    have hdec : (instDecidableEqSum : DecidableEq V)=Classical.decEq V := Subsingleton.elim _ _
    rw [hdec] at hcc
    simpa [Finset.card_univ] using hh.trans hcc
  have hA : Fintype.card (Left w.c)=q := by
    have hn := native_side_card w.e0
    change Fintype.card V=2*Fintype.card (Left w.c)-1 at hn
    omega
  have hbasis : Basis (mark G rs) := by
    apply (original_basis_iff_tree G rs i0).mpr ⟨w,?_⟩ |>.2
    by_cases h:d=1
    · have hq1 : q=1 := by simp [q,h]
      have hrS : w.r∈activeSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
      have hS := Finset.card_pos.mpr ⟨w.r,hrS⟩
      have hfull : activeSet w=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ,hA]; omega)
      have hXS : markerSet w=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ,hA,hmarked]; omega)
      refine ⟨hfull,?_⟩
      intro u hu
      have hn := (marked_iff w u).mpr hu
      rw [hXS] at hn
      exact False.elim (hn (Finset.mem_univ _))
    · have hq2 : q=2*d-2 := by simp [q,h]
      apply maximal_shape_of_sharp w (by rw [hmarked]; omega) (by rw [hA,hmarked]; omega)
      rw [←high_count_eq w]
      simp only [nativeDegree_eq_mathlib]
      have he : (2*q-1-3)/4=d-2 := by omega
      have hc : (Finset.univ.filter (fun v=>3≤G.degree v)).card = d-2 := hcount.trans (by rw [he,min_self])
      rw [hmarked]
      exact hc
  refine ⟨V,inferInstance,G,rs,hinj,hb,hbasis,?_⟩
  rw [hcard]
  dsimp [q]
  split <;> omega

#print axioms maximal_shape_of_sharp
#print axioms maximal_basis_exists
end
end LovaszMin.BipartiteBasis
