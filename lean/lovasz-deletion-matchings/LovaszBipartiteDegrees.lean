import LovaszBipartiteNativeTree
import LovaszBipartiteTreeCount

namespace LovaszMin.BipartiteDegrees
open Classical Relation BipartitePairing BipartiteStructure
noncomputable section

def outSet {A : Type*} [Fintype A] (T : A → A → Prop) (a : A) : Finset A :=
  Finset.univ.filter (T a)

theorem selected_left_degree {V : Type*} [Fintype V] {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (hloop : ∀ u, ¬T u u) (hno : ∀ u, ¬T u r) (a : Left c) :
    nativeDegree (selectGraph c r e0 T) a.val = (outSet T a).card + (if a = r then 0 else 1) := by
  classical
  let F : Finset (BipartiteFlip.Away r) := Finset.univ.filter (fun v => a = v.val ∨ T a v.val)
  let H := selectGraph c r e0 T
  have himg : (Finset.univ.filter (H.Adj a.val)) = (F.image (fun v => (e0 v).val)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro hx
      have hx' : H.Adj a.val x := hx
      obtain ⟨a',b,h,ht⟩ := hx'
      rcases h with ⟨hea,heb⟩ | ⟨heb,hea⟩
      · have ha : a = a' := Subtype.ext hea
        have hmem : e0.symm b ∈ F := by
          simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
          simpa [ha] using ht
        exact ⟨e0.symm b,hmem,by simp [heb]⟩
      · have hc := a.property
        rw [hea,b.property] at hc
        contradiction
    · rintro ⟨v,hv,rfl⟩
      apply (select_adj_iff e0 T a (e0 v)).mpr
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      simpa using hv
  have hinj : Function.Injective (fun v : BipartiteFlip.Away r => (e0 v).val) :=
    Subtype.val_injective.comp e0.injective
  have hcard : nativeDegree H a.val = F.card := by
    unfold nativeDegree
    rw [himg, Finset.card_image_of_injective _ hinj]
  let B : Finset (Left c) := if a = r then ∅ else {a}
  have himg' : F.image (fun v => v.val) = (outSet T a) ∪ B := by
    ext v
    simp only [Finset.mem_union,Finset.mem_image,outSet,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and] at hu
      rcases hu with he | he
      · right
        have har : a ≠ r := fun har => u.property (he ▸ har)
        simp [B,he,u.property]
      · exact Or.inl he
    · intro hv
      have hvr : v ≠ r := by
        rcases hv with h | h
        · intro he
          exact hno a (he ▸ h)
        · by_cases har : a = r
          · simp [B,har] at h
          · have hv : v = a := by simpa [B,har] using h
            exact hv ▸ har
      refine ⟨⟨v,hvr⟩, ?_,rfl⟩
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases hv with h | h
      · exact Or.inr h
      · by_cases har : a = r
        · simp [B,har] at h
        · exact Or.inl (by simpa [B,har,eq_comm] using h)
  have hdisj : Disjoint (outSet T a) B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    by_cases har : a = r
    · simp [B,har] at hb
    · have he : x = a := by simpa [B,har] using hb
      subst x
      exact hloop a ((Finset.mem_filter.mp hx).2)
  have hBcard : B.card = if a = r then 0 else 1 := by by_cases h : a = r <;> simp [B,h]
  rw [hcard,← Finset.card_image_of_injective F (fun _ _ h => Subtype.ext h),
    himg',Finset.card_union_of_disjoint hdisj,hBcard]

theorem selected_right_degree_le_two {V : Type*} [Fintype V] {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (hpar : ∀ u v w, T u w → T v w → u = v) (b : Right c) :
    nativeDegree (selectGraph c r e0 T) b.val ≤ 2 := by
  classical
  let H := selectGraph c r e0 T
  let v := (e0.symm b).val
  let p := if h : ∃ u, T u v then Classical.choose h else v
  have hsub : (Finset.univ.filter (H.Adj b.val)) ⊆ ({v.val,p.val} : Finset V) := by
    intro x hx
    have hAdj := (Finset.mem_filter.mp hx).2.symm
    obtain ⟨a,b',he,ht⟩ := hAdj
    rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have heB : b = b' := Subtype.ext hb
      have ht' : a = v ∨ T a v := by simpa [v,heB] using ht
      rw [ha]
      rcases ht' with h | h
      · simp [h]
      · have hex : ∃ u, T u v := ⟨a,h⟩
        have hh : T p v := by simpa [p,hex] using Classical.choose_spec hex
        have he := hpar _ _ _ h hh
        simp [he]
    · have hc := b.property
      rw [ha,a.property] at hc
      contradiction
  unfold nativeDegree
  have hle := Finset.card_le_card hsub
  have hh : ({v.val,p.val} : Finset V).card ≤ 2 := by
    by_cases he : v.val = p.val <;> simp [he]
  exact hle.trans hh

def activeSet {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) : Finset (Left w.c) :=
  Finset.univ.filter (ReflTransGen (Arc G w.r w.e0) w.r)

def parentFn {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (v : Left w.c) : Left w.c :=
  if h : ReflTransGen (Arc G w.r w.e0) w.r v ∧ v ≠ w.r then
    BipartiteReach.parent (Arc G w.r w.e0) w.r v h else w.r

theorem treeArc_iff_parent {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (u v : Left w.c) :
    BipartiteReach.TreeArc (Arc G w.r w.e0) w.r u v ↔
      v ∈ (activeSet w).erase w.r ∧ parentFn w v = u := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨Finset.mem_erase.mpr ⟨h.2,by simp [activeSet,h.1]⟩,
      by simp [parentFn,h,he]⟩
  · rintro ⟨hv,he⟩
    obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hv
    have h : ReflTransGen (Arc G w.r w.e0) w.r v ∧ v ≠ w.r :=
      ⟨(Finset.mem_filter.mp hr).2,hn⟩
    exact ⟨h,by simpa [parentFn,h] using he.symm⟩

theorem outSet_eq_children {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (u : Left w.c) :
    outSet (BipartiteReach.TreeArc (Arc G w.r w.e0) w.r) u =
      ((activeSet w).erase w.r).filter (fun v => parentFn w v = u) := by
  ext v
  simp [outSet,treeArc_iff_parent]

theorem original_left_degree {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (u : Left w.c) :
    nativeDegree G u.val =
      LovaszBipartiteTreeCount.childDegree (activeSet w) w.r (parentFn w) u +
      (if u = w.r then 0 else 1) := by
  have hh := selected_left_degree w.e0 (BipartiteReach.TreeArc (Arc G w.r w.e0) w.r)
    (fun _ h => Nat.lt_irrefl _ (BipartiteReach.tree_rank_strict h))
    (fun _ => BipartiteReach.tree_no_root_in) u
  rw [← w.graph_eq,outSet_eq_children w u] at hh
  exact hh

theorem original_right_degree_le_two {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (b : Right w.c) :
    nativeDegree G b.val ≤ 2 := by
  have hh := selected_right_degree_le_two w.e0 (BipartiteReach.TreeArc (Arc G w.r w.e0) w.r)
    (fun _ _ _ => BipartiteReach.tree_parent_unique) b
  rwa [← w.graph_eq] at hh

#print axioms selected_left_degree
#print axioms selected_right_degree_le_two
#print axioms original_left_degree
#print axioms original_right_degree_le_two
end
end LovaszMin.BipartiteDegrees
