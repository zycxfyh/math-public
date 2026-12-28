import LovaszFourPendantGeometry
import LovaszBasisOriginalOrder

namespace LovaszMin.FourSevenNoLeaf
open Classical BasisCatalog FourSmall FourSmallGeneral FourPendantPair FourPendantGeometry FourFiveAudit
noncomputable section

theorem cut_card_five {u v : Fin 7} (hne : u≠v) :
    Fintype.card (CutV u v)=5 := by
  have h := Fintype.card_congr (insertPairEquiv hne)
  simp at h
  omega

theorem cut_degree_exact {N : Nat} {g : Graph N} {u v : Fin N}
    (x : CutV u v) (hu : g.adj x.val u≠true) (hv : g.adj x.val v≠true) :
    (cutGraph g u v).degree x=degree g x.val := by
  let emb : CutV u v ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  have h : ((cutGraph g u v).neighborFinset x).map emb =
      Finset.univ.filter (fun y=>g.adj x.val y=true) := by
    ext w
    constructor
    · intro hw
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(SimpleGraph.mem_neighborFinset _ _ _).mp hy⟩
    · intro hw
      have he := (Finset.mem_filter.mp hw).2
      have hU : w≠u := fun heq=>hu (by simpa [heq] using he)
      have hV : w≠v := fun heq=>hv (by simpa [heq] using he)
      exact Finset.mem_map.mpr ⟨⟨w,hU,hV⟩,(SimpleGraph.mem_neighborFinset _ _ _).mpr he,rfl⟩
  have hc := congrArg Finset.card h
  rw [Finset.card_map] at hc
  simpa only [←degree_eq_filter_card,SimpleGraph.card_neighborFinset_eq_degree] using hc

theorem cut_high_loss_le_one {N : Nat} {g : Graph N} {u v a : Fin N}
    (hu : degree g u≤2) (hv : degree g v≤2)
    (he : ∀ x : CutV u v,x.val≠a → g.adj x.val u≠true ∧ g.adj x.val v≠true) :
    (High g).card ≤ (Finset.univ.filter (fun x=>3≤(cutGraph g u v).degree x)).card+1 := by
  let H := Finset.univ.filter (fun x=>3≤(cutGraph g u v).degree x)
  let emb : CutV u v ↪ Fin N := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : (High g).erase a⊆H.map emb := by
    intro x hx
    have hd := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hxU : x≠u := by intro h;rw [h] at hd;omega
    have hxV : x≠v := by intro h;rw [h] at hd;omega
    let y : CutV u v := ⟨x,hxU,hxV⟩
    have hy := he y (Finset.mem_erase.mp hx).1
    refine Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rwa [cut_degree_exact y hy.1 hy.2]
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  by_cases h:a∈High g
  · have h' := Finset.card_erase_add_one h
    change (High g).card ≤ H.card+1
    omega
  · rw [Finset.erase_eq_of_notMem h] at hc
    change (High g).card ≤ H.card+1
    omega

theorem cut_bound5 {g : Graph 7} {q : Fin 4→Fin 7} {u v : Fin 7}
    (hne:u≠v) (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (r : Fin 4→CutV u v)
    (hI : ∀ i, Perfect g (some (q i)) ↔ NativePerfect (cutGraph g u v) {r i})
    (hR : ∀ a b : CutV u v,∀ i,
      Perfect (removeEdge g a.val b.val) (some (q i)) ↔
        NativePerfect (nativeRemove (cutGraph g u v) a b) {r i}) :
    (Finset.univ.filter (fun x=>3≤(cutGraph g u v).degree x)).card≤2 := by
  apply matching_order_five_at_most_two (cutGraph g u v) (fun i=>{r i}) (cut_card_five hne)
  · intro i;simp
  · intro i
    exact (nativePerfect_iff_subgraphMatching _ _).mp ((hI i).mp (ha i))
  · intro a b he
    obtain ⟨i,hi⟩ := hm a.val b.val he
    refine ⟨i,?_⟩
    intro h
    exact hi ((hR a b i).mpr ((nativePerfect_iff_subgraphMatching _ _).mpr h))

theorem no_leaf_high7 {g : Graph 7} {q : Fin 4→Fin 7}
    (hq : Function.Injective q) (hm : MinimalT g (some∘q))
    {ms : Fin 4→Fin 7→Fin 7} (hM : ∀ i,Matching g (some (q i)) (ms i))
    (hh : 4≤(High g).card) {u v : Fin 7} (hl : Leaf g u v) : False := by
  have huv := adj_ne ((hl v).mpr rfl)
  have ha (i : Fin 4) : Perfect g (some (q i)) := ⟨ms i,hM i⟩
  have hd := leaf_degree hl
  obtain ⟨hvr,hshape⟩ := leaf_shapes hq hm hM hl
  have hv (i : Fin 4) : q i≠v := fun he=>hvr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  rcases hshape with ⟨hur,hvl⟩|⟨a,hav,hmid⟩
  · have hu (i : Fin 4) : q i≠u := fun he=>hur (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    let r : Fin 4→CutV u v := fun i=>⟨q i,hu i,hv i⟩
    have hI (i : Fin 4) : Perfect g (some (q i)) ↔ NativePerfect (cutGraph g u v) {r i} :=
      native_cut_pair_equiv (leaf_cut_spec (hu i) (hv i) hl)
    have hR (a b : CutV u v) (i : Fin 4) :
        Perfect (removeEdge g a.val b.val) (some (q i)) ↔
          NativePerfect (nativeRemove (cutGraph g u v) a b) {r i} := by
      rw [←cut_remove]
      exact native_cut_pair_equiv (leaf_cut_spec (hu i) (hv i) (remove_retained_preserves_leaf hl a b))
    have hb := cut_bound5 huv ha hm r hI hR
    have hdeg := leaf_degree hvl
    have hloss := cut_high_loss_le_one (a:=u) (show degree g u≤2 by omega)
        (show degree g v≤2 by omega) (by
      intro x _
      exact ⟨fun he=>x.property.2 ((hl _).mp (adj_symm he)),
        fun he=>x.property.1 ((hvl _).mp (adj_symm he))⟩)
    omega
  · let r : Fin 4→CutV u v := fun i=>if h:q i=u then ⟨a,hmid.1.symm,hav⟩ else ⟨q i,h,hv i⟩
    have hI (i : Fin 4) : Perfect g (some (q i)) ↔ NativePerfect (cutGraph g u v) {r i} := by
      by_cases h:q i=u
      · simpa only [r,dif_pos h,h] using native_cut_pair_equiv (deleted_leaf_cut_spec hmid hav)
      · simpa only [r,dif_neg h] using native_cut_pair_equiv (leaf_cut_spec h (hv i) hl)
    have hR (x y : CutV u v) (i : Fin 4) :
        Perfect (removeEdge g x.val y.val) (some (q i)) ↔
          NativePerfect (nativeRemove (cutGraph g u v) x y) {r i} := by
      rw [←cut_remove]
      by_cases h:q i=u
      · simpa only [r,dif_pos h,h] using native_cut_pair_equiv
          (deleted_leaf_cut_spec (remove_retained_preserves_mid hmid x y) hav)
      · simpa only [r,dif_neg h] using native_cut_pair_equiv
          (leaf_cut_spec h (hv i) (remove_retained_preserves_leaf hl x y))
    have hb := cut_bound5 huv ha hm r hI hR
    have hdeg := mid_degree hmid
    have hloss := cut_high_loss_le_one (a:=a) (show degree g u≤2 by omega)
        (show degree g v≤2 by omega) (by
      intro x hx
      refine ⟨fun he=>x.property.2 ((hl _).mp (adj_symm he)),?_⟩
      intro he
      rcases (hmid.2 _).mp (adj_symm he) with h|h
      · exact x.property.1 h
      · exact hx h)
    omega

#print axioms cut_degree_exact
#print axioms cut_high_loss_le_one
#print axioms cut_bound5
#print axioms no_leaf_high7
end
end LovaszMin.FourSevenNoLeaf
