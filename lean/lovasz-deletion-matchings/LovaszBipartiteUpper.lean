import LovaszBipartiteDegrees

namespace LovaszMin.BipartiteUpper
open Classical Relation BipartitePairing BipartiteStructure BipartiteDegrees LovaszBipartiteTreeCount
noncomputable section

theorem tree_parent_mem {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (v : Left w.c) (hv : v ∈ (activeSet w).erase w.r) :
    parentFn w v ∈ activeSet w := by
  have ht := (treeArc_iff_parent w (parentFn w v) v).mpr ⟨hv,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(BipartiteNativeTree.treeArc_reachable ht).1⟩

theorem positive_children_active {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (a : Left w.c)
    (hp : 0 < childDegree (activeSet w) w.r (parentFn w) a) :
    a ∈ activeSet w := by
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hv
  rw [← he]
  exact tree_parent_mem w v hr

theorem root_has_children_of_high {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0)
    (hh : 0 < (highSet (activeSet w) w.r (childDegree (activeSet w) w.r (parentFn w))).card) :
    0 < childDegree (activeSet w) w.r (parentFn w) w.r := by
  classical
  by_contra hn
  have hz : childDegree (activeSet w) w.r (parentFn w) w.r = 0 := by omega
  have hno (v : Left w.c) : ¬BipartiteReach.TreeArc (Arc G w.r w.e0) w.r w.r v := by
    intro ht
    have hm := (treeArc_iff_parent w w.r v).mp ht
    have hp : v ∈ ((activeSet w).erase w.r).filter (fun x => parentFn w x = w.r) :=
      Finset.mem_filter.mpr hm
    have hpos := Finset.card_pos.mpr ⟨v,hp⟩
    change 0 < childDegree (activeSet w) w.r (parentFn w) w.r at hpos
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hh
  obtain ⟨hv,hhigh⟩ := Finset.mem_filter.mp hv
  have hr := (Finset.mem_filter.mp hv).2
  have htree := (BipartiteReach.tree_preserves_reach _ _ _).mp hr
  have he := (Relation.reflTransGen_iff_eq hno).mp htree
  subst v
  simp [High,hz] at hhigh

theorem zero_children_leaf {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (v : Left w.c) (hv : v ∈ activeSet w) (hn : v ≠ w.r)
    (hz : childDegree (activeSet w) w.r (parentFn w) v = 0) :
    ∃ i, roots i = v.val := by
  apply w.leaves_marked v ((Finset.mem_filter.mp hv).2) hn
  intro u hu
  have hm := (treeArc_iff_parent w v u).mp hu
  have hm' : u ∈ ((activeSet w).erase w.r).filter (fun x => parentFn w x = v) := Finset.mem_filter.mpr hm
  have hpos := Finset.card_pos.mpr ⟨u,hm'⟩
  change 0 < childDegree (activeSet w) w.r (parentFn w) v at hpos
  omega

def markerSet {V I : Type*} [Fintype I] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) : Finset (Left w.c) :=
  Finset.univ.image (fun i => ⟨roots i,w.root_left i⟩)

theorem markerSet_card {V I : Type*} [Fintype I] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) :
    (markerSet w).card = (Finset.univ.image roots).card := by
  have h : (markerSet w).image (fun a => a.val) = Finset.univ.image roots := by
    simp only [markerSet,Finset.image_image]
    rfl
  rw [←h,Finset.card_image_of_injective _ Subtype.val_injective]

theorem native_side_card {V : Type*} [Fintype V] {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) :
    Fintype.card V = 2 * Fintype.card (Left c) - 1 := by
  classical
  let : Nonempty (Left c) := ⟨r⟩
  have hA : Fintype.card (Left c) ≠ 0 := Fintype.card_ne_zero (α := Left c)
  have hB : Fintype.card (Right c) = Fintype.card (Left c) - 1 := by
    rw [← Fintype.card_congr e0]
    rw [Fintype.card_subtype_compl (fun v : Left c => v = r)]
    simp [Fintype.card_subtype]
  have he : {v : V // ¬ c v = true} ≃ Right c :=
    Equiv.subtypeEquivRight (fun v => by cases h : c v <;> simp [h])
  have hc : Fintype.card (Right c) = Fintype.card V - Fintype.card (Left c) := by
    rw [← Fintype.card_congr he,Fintype.card_subtype_compl]
  have hl : Fintype.card (Left c) ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun v : Left c => v.val) Subtype.val_injective
  omega

theorem high_count_eq {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) :
    (Finset.univ.filter (fun v => 3 ≤ nativeDegree G v)).card =
      (highSet (activeSet w) w.r (childDegree (activeSet w) w.r (parentFn w))).card := by
  classical
  let S := activeSet w
  let d := childDegree S w.r (parentFn w)
  have hleft (a : Left w.c) : 3 ≤ nativeDegree G a.val ↔ High w.r d a := by
    rw [original_left_degree w a]
    unfold High
    by_cases h : a = w.r <;> simp [h,d,S] <;> omega
  have heq :
      Finset.univ.filter (fun v => 3 ≤ nativeDegree G v) =
        (highSet S w.r d).image (fun a => a.val) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hv
      cases hc : w.c v with
      | false =>
        have hh := original_right_degree_le_two w (⟨v,hc⟩ : Right w.c)
        change nativeDegree G v ≤ 2 at hh
        omega
      | true =>
        let a : Left w.c := ⟨v,hc⟩
        have h : High w.r d a := (hleft a).mp hv
        have hpos : 0 < d a := by
          unfold High at h
          split at h <;> omega
        exact ⟨a,Finset.mem_filter.mpr ⟨positive_children_active w a hpos,h⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact (hleft a).mpr (Finset.mem_filter.mp ha).2
  rw [heq,Finset.card_image_of_injective _ Subtype.val_injective]

theorem high_bound_of_structure {V I : Type*} [Fintype V] [Fintype I]
    {G : SimpleGraph V} {roots : I → V} {i0 : I} (w : OriginalTree G roots i0) :
    (Finset.univ.filter (fun v => 3 ≤ nativeDegree G v)).card ≤
      min ((Finset.univ.image roots).card-2) ((Fintype.card V-3)/4) := by
  classical
  have hq : (activeSet w).card ≤ Fintype.card (Left w.c) := Finset.card_le_univ _
  have hr : w.r ∈ activeSet w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
  have hrX : w.r ∈ markerSet w :=
    Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,Subtype.ext w.r_is_root.symm⟩
  have hmark : ∀ v ∈ activeSet w, v ≠ w.r →
      childDegree (activeSet w) w.r (parentFn w) v = 0 → v ∈ markerSet w := by
    intro v hv hn hz
    obtain ⟨i,hi⟩ := zero_children_leaf w v hv hn hz
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext hi⟩
  have hh := parent_high_bound (activeSet w) (markerSet w) w.r (parentFn w)
     (Fintype.card (Left w.c)) hr hrX hq (tree_parent_mem w) (root_has_children_of_high w) hmark
  rwa [markerSet_card w,← native_side_card w.e0,← high_count_eq w] at hh

/-- Exact upper bound in the original Mathlib graph matching semantics, for
arbitrary singleton tests (including duplicate roots). d counts DISTINCT roots. -/
theorem singleton_bipartite_high_bound {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I → V) (i0 : I)
    (hb : NativeBipartite G)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤
      min ((Finset.univ.image roots).card-2) ((Fintype.card V-3)/4) := by
  obtain ⟨w⟩ := original_tree G roots i0 hb ha hm
  have h := high_bound_of_structure w
  simpa only [nativeDegree_eq_mathlib] using h

#print axioms native_side_card
#print axioms high_count_eq
#print axioms singleton_bipartite_high_bound
end
end LovaszMin.BipartiteUpper
