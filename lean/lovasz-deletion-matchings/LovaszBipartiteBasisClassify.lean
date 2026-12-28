import LovaszBipartiteBasisShape
import LovaszBipartiteBasisCount

namespace LovaszMin.BipartiteBasis
open Classical Relation BipartitePairing BipartiteStructure
open BipartiteDegrees BipartiteUpper BipartiteNativeTree BipartiteRankMin
open LovaszBipartiteTreeCount LovaszBipartiteBasisCount
open scoped BigOperators
noncomputable section

theorem degree_leaf {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (h : Leaf G u v) : nativeDegree G u=1 := by
  have he : Finset.univ.filter (G.Adj u)={v} := by ext x; simp [h x]
  unfold nativeDegree
  rw [he]
  simp

theorem degree_mid {V : Type*} [Fintype V] {G : SimpleGraph V} {u a v : V}
    (h : Mid G u a v) : nativeDegree G u=2 := by
  have he : Finset.univ.filter (G.Adj u)={a,v} := by ext x; simp [h.2 x]
  unfold nativeDegree
  rw [he]
  simp [h.1]

theorem reduced_of_unmarked_left {V I : Type*} [Fintype V] (G : SimpleGraph V) (roots : I→V)
    (c : V→Bool) (hc : ∀ u v,G.Adj u v→c u≠c v)
    (hhigh : ∀ u, c u=true → Unmarked roots u → 3≤nativeDegree G u)
    (ha : Admissible (mark G roots)) (hm : EdgeMinimal (mark G roots)) :
    Basis (mark G roots) := by
  apply basis_of_reduced G roots ha hm
  · intro u v hu hv hlu hlv
    have he := hc u v ((hlu v).mpr rfl)
    cases hcu:c u <;> cases hcv:c v <;> simp_all
    · have hh := hhigh v hcv hv
      rw [degree_leaf hlv] at hh
      omega
    · have hh := hhigh u hcu hu
      rw [degree_leaf hlu] at hh
      omega
  · intro u v a b hu hv hum hvm
    have he := hc u v ((hum.2 v).mpr (Or.inr rfl))
    cases hcu:c u <;> cases hcv:c v <;> simp_all
    · have hh := hhigh v hcv hv
      rw [degree_mid hvm] at hh
      omega
    · have hh := hhigh u hcu hu
      rw [degree_mid hum] at hh
      omega

theorem originalTree_admissible {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) : Admissible (mark G roots) := by
  intro i
  let T := BipartiteReach.TreeArc (Arc G w.r w.e0) w.r
  let s : Left w.c := ⟨roots i,w.root_left i⟩
  have hr : ReflTransGen T w.r s := (BipartiteReach.tree_preserves_reach _ _ _).mp (w.roots_reach i)
  have hp := selected_perfect_of_reach w.e0 T (BipartiteReach.rank (Arc G w.r w.e0) w.r)
    (fun _ _ h=>BipartiteReach.tree_rank_strict h) hr
  exact (congrArg (fun H : SimpleGraph V=>NativePerfect H {roots i}) w.graph_eq).mpr hp

theorem originalTree_minimal {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) : EdgeMinimal (mark G roots) := by
  let T := BipartiteReach.TreeArc (Arc G w.r w.e0) w.r
  let rank := BipartiteReach.rank (Arc G w.r w.e0) w.r
  let rs (i : I) : Left w.c := ⟨roots i,w.root_left i⟩
  have hr : rs i0=w.r := Subtype.ext w.r_is_root.symm
  have hRank : ∀ u v,T u v → rank u<rank v := fun _ _ h=>BipartiteReach.tree_rank_strict h
  have hcover : ∀ u v,T u v→∃ i,ReflTransGen T v (rs i) := by
    intro u v he
    obtain ⟨s,hs,hl⟩ := ranked_reaches_leaf T rank hRank v
    have hvs : ReflTransGen (Arc G w.r w.e0) w.r s := by
      have hv := (BipartiteReach.tree_preserves_reach _ _ _).mp (treeArc_reachable he).2
      exact (BipartiteReach.tree_preserves_reach _ _ _).mpr (hv.trans hs)
    have hsn : s≠w.r := by
      intro h
      rcases (Relation.ReflTransGen.cases_tail_iff T v s).mp hs with heq|⟨a,_,ha⟩
      · have hv : v=w.r := heq.symm.trans h
        exact BipartiteReach.tree_no_root_in (hv ▸ he)
      · exact BipartiteReach.tree_no_root_in (h ▸ ha)
    obtain ⟨i,hi⟩ := w.leaves_marked s hvs hsn hl
    exact ⟨i,(Subtype.ext hi : rs i=s).symm ▸ hs⟩
  have hm := expansion_minimal w.e0 T rank hRank
    (fun _=>BipartiteReach.tree_no_root_in)
    (fun _ _ _=>BipartiteReach.tree_parent_unique) rs i0 hr hcover
  intro a b he
  have hEq := congrArg (fun H : SimpleGraph V=>H.Adj a b) w.graph_eq
  obtain ⟨i,hi⟩ := hm a b (hEq.mp he)
  refine ⟨i,?_⟩
  intro hp
  exact hi ((congrArg (fun H : SimpleGraph V=>NativePerfect (nativeRemove H a b) {roots i}) w.graph_eq).mp hp)

/-- A finite singleton deletion basis is exactly a full compressed
parent tree (no outside reference pairs), whose unmarked old vertices
have degree at least three. All marked vertices are on the old side.
The native OriginalTree records expansion of EVERY edge once. -/
def TreeBasis {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) : Prop :=
  activeSet w=Finset.univ ∧ ∀ u : Left w.c, Unmarked roots u.val→3≤nativeDegree G u.val

theorem original_basis_iff_tree {V I : Type*} [Fintype V] (G : SimpleGraph V) (roots : I→V) (i0 : I) :
    NativeBipartite G ∧ Basis (mark G roots) ↔
      ∃ w : OriginalTree G roots i0, TreeBasis w := by
  constructor
  · rintro ⟨hb,hB⟩
    have ha := hB.1
    have hm := basis_edgeMinimal hB
    obtain ⟨w⟩ := original_tree G roots i0 hb
      (fun i=>(nativePerfect_iff_subgraphMatching _ _).mp (ha i))
      (fun a b he=>by
        obtain ⟨i,hi⟩ := hm a b he
        exact ⟨i,fun h=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr h)⟩)
    exact ⟨w,basis_all_active w hB,basis_unmarked_high w hB⟩
  · rintro ⟨w,hw⟩
    refine ⟨⟨w.c,w.cross⟩,?_⟩
    exact reduced_of_unmarked_left G roots w.c w.cross
      (fun u hc hu=>hw.2 ⟨u,hc⟩ hu) (originalTree_admissible w) (originalTree_minimal w)

theorem marker_subset_active {V I : Type*} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {roots : I→V} {i0 : I} (w : OriginalTree G roots i0) :
    markerSet w⊆activeSet w := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.roots_reach i⟩

theorem shape_high {V I : Type*} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {roots : I→V} {i0 : I} (w : OriginalTree G roots i0) (hw : TreeBasis w) :
    ∀ u∈activeSet w,u∉markerSet w→u∈highSet (activeSet w) w.r (childDegree (activeSet w) w.r (parentFn w)) := by
  intro u hu hn
  have hh := hw.2 u ((marked_iff w u).mp hn)
  rw [original_left_degree w u] at hh
  apply Finset.mem_filter.mpr
  refine ⟨hu,?_⟩
  unfold High
  split <;> split at hh <;> simp_all <;> omega

theorem shape_high_bound {V I : Type*} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {roots : I→V} {i0 : I} (w : OriginalTree G roots i0) :
    (highSet (activeSet w) w.r (childDegree (activeSet w) w.r (parentFn w))).card≤(markerSet w).card-2 := by
  have hh := high_bound_of_structure w
  rw [high_count_eq w,←markerSet_card w] at hh
  exact hh.trans (min_le_left _ _)

theorem basis_order_bound {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I→V) (i0 : I)
    (hb : NativeBipartite G) (hB : Basis (mark G roots)) :
    let d:=(Finset.univ.image roots).card
    Fintype.card V ≤ if d=1 then 1 else 4*d-5 := by
  obtain ⟨w,hw⟩ := (original_basis_iff_tree G roots i0).mp ⟨hb,hB⟩
  have hh := odd_basis_order_bound (activeSet w) (markerSet w) w.r
    (childDegree (activeSet w) w.r (parentFn w)) (shape_high w hw) (shape_high_bound w)
  rw [hw.1,Finset.card_univ,←native_side_card w.e0,markerSet_card w] at hh
  exact hh

theorem basis_maximal_degrees {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I→V) (i0 : I)
    (hb : NativeBipartite G) (hB : Basis (mark G roots))
    (hd : 2≤(Finset.univ.image roots).card)
    (hmax : Fintype.card V=4*(Finset.univ.image roots).card-5) :
    ∃ w : OriginalTree G roots i0, TreeBasis w ∧
      ∀ u : Left w.c,nativeDegree G u.val=if Unmarked roots u.val then 3 else 1 := by
  obtain ⟨w,hw⟩ := (original_basis_iff_tree G roots i0).mp ⟨hb,hB⟩
  let S:=activeSet w
  let X:=markerSet w
  let d:=childDegree S w.r (parentFn w)
  have hXS := marker_subset_active w
  have hrX : w.r∈X := Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,Subtype.ext w.r_is_root.symm⟩
  have hrS := hXS hrX
  have hc := shape_high w hw
  have hh := shape_high_bound w
  have hd' : 2≤X.card := by simpa [X,markerSet_card w] using hd
  have hcard : S.card=2*X.card-2 := by
    have hsum := native_side_card w.e0
    have hS : S.card=Fintype.card (Left w.c) := by simp [S,hw.1]
    have hX := markerSet_card w
    change X.card=(Finset.univ.image roots).card at hX
    rw [←hS] at hsum
    omega
  have hrpos : 0<d w.r := by
    by_contra hn
    have hzero : d w.r=0 := by omega
    have hp : 0 < (S.erase w.r).card := by rw [Finset.card_erase_of_mem hrS,hcard]; omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
    have hu' := (Finset.mem_erase.mp hu).2
    have ht := (BipartiteReach.tree_preserves_reach _ _ _).mp (Finset.mem_filter.mp hu').2
    have hno : ∀ v, ¬BipartiteReach.TreeArc (Arc G w.r w.e0) w.r w.r v := by
      intro v he
      have hmem : v∈(S.erase w.r).filter (fun x=>parentFn w x=w.r) :=
        Finset.mem_filter.mpr ((treeArc_iff_parent w w.r v).mp he)
      have hpos : 0<d w.r := Finset.card_pos.mpr ⟨v,hmem⟩
      omega
    have he := (Relation.reflTransGen_iff_eq hno).mp ht
    exact (Finset.mem_erase.mp hu).1 he
  have hsum := child_sum S w.r (parentFn w) hrS (tree_parent_mem w)
  obtain ⟨hr,hmark,hun⟩ := maximal_outdegrees S X w.r d hXS hrX hrpos hc hh hd' hcard hsum
  refine ⟨w,hw,?_⟩
  intro u
  rw [original_left_degree w u]
  change d u+(if u=w.r then 0 else 1)=_
  by_cases he : u=w.r
  · subst u
    have hnot : ¬Unmarked roots w.r.val := fun h=>h i0 w.r_is_root.symm
    simp [hr,hnot]
  · by_cases hm : Unmarked roots u.val
    · have huS : u∈S := by simp [S,hw.1]
      have hz := hun u huS ((marked_iff w u).mpr hm)
      simp [he,hm,hz]
    · have huX : u∈X := by
        by_contra h
        exact hm ((marked_iff w u).mp h)
      simp [he,hm,hmark u huX he]

#print axioms original_basis_iff_tree
#print axioms basis_order_bound
#print axioms basis_maximal_degrees
end
end LovaszMin.BipartiteBasis
