import LovaszBipartiteBasisLocal

namespace LovaszMin.BipartiteBasis
open Classical Relation BipartitePairing BipartiteStructure
open BipartiteDegrees BipartiteUpper BipartiteNativeTree LovaszBipartiteTreeCount
noncomputable section

theorem left_ne_right {V : Type*} {c : V→Bool} (a : Left c) (b : Right c) : a.val≠b.val := by
  intro h
  have hc := a.property
  rw [h,b.property] at hc
  contradiction

theorem original_adj_left {V I : Type*} {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (a : Left w.c) (x : V) :
    G.Adj a.val x ↔ ∃ b : Right w.c,x=b.val ∧
      (a=(w.e0.symm b).val ∨ BipartiteReach.TreeArc (Arc G w.r w.e0) w.r a (w.e0.symm b).val) := by
  constructor
  · intro he
    have hx : w.c x=false := by
      have hn := w.cross _ _ he
      rw [a.property] at hn
      cases hc:w.c x <;> simp_all
    let b : Right w.c := ⟨x,hx⟩
    have he' := (congrArg (fun H : SimpleGraph V=>H.Adj a.val b.val) w.graph_eq).mp he
    exact ⟨b,rfl,(select_adj_iff _ _ a b).mp he'⟩
  · rintro ⟨b,rfl,hb⟩
    exact (congrArg (fun H : SimpleGraph V=>H.Adj a.val b.val) w.graph_eq).mpr ((select_adj_iff _ _ a b).mpr hb)

theorem original_adj_right {V I : Type*} {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (b : Right w.c) (x : V) :
    G.Adj b.val x ↔ ∃ a : Left w.c,x=a.val ∧
      (a=(w.e0.symm b).val ∨ BipartiteReach.TreeArc (Arc G w.r w.e0) w.r a (w.e0.symm b).val) := by
  constructor
  · intro he
    have hx : w.c x=true := by
      have hn := w.cross _ _ he
      rw [b.property] at hn
      cases hc:w.c x <;> simp_all
    let a : Left w.c := ⟨x,hx⟩
    have he' := he.symm
    have he'' := (congrArg (fun H : SimpleGraph V=>H.Adj a.val b.val) w.graph_eq).mp he'
    exact ⟨a,rfl,(select_adj_iff _ _ a b).mp he''⟩
  · rintro ⟨a,rfl,hb⟩
    exact ((congrArg (fun H : SimpleGraph V=>H.Adj a.val b.val) w.graph_eq).mpr ((select_adj_iff _ _ a b).mpr hb)).symm

theorem right_unmarked {V I : Type*} {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (b : Right w.c) : Unmarked roots b.val := by
  intro i h
  have hh := w.root_left i
  rw [h,b.property] at hh
  contradiction

theorem marked_iff {V I : Type*} [Fintype I] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (a : Left w.c) :
    a∉markerSet w ↔ Unmarked roots a.val := by
  simp only [markerSet,Finset.mem_image,Finset.mem_univ,true_and,not_exists]
  exact ⟨fun h i he=>h i (Subtype.ext he),fun h i he=>h i (congrArg Subtype.val he)⟩

theorem inactive_pair {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (u : Left w.c) (hu : u∉activeSet w) :
    ∃ b : Right w.c,Unmarked roots u.val ∧ Unmarked roots b.val ∧
      Leaf G u.val b.val ∧ Leaf G b.val u.val := by
  have hreach : ¬ReflTransGen (Arc G w.r w.e0) w.r u := by simpa [activeSet] using hu
  have hne : u≠w.r := fun he=>hreach ((congrArg (fun x=>ReflTransGen (Arc G w.r w.e0) w.r x) he).mpr ReflTransGen.refl)
  let b := w.e0 ⟨u,hne⟩
  have hb : (w.e0.symm b).val=u := by simp [b]
  have hUn : Unmarked roots u.val := by
    intro i hi
    have hh := w.roots_reach i
    have he : (⟨roots i,w.root_left i⟩ : Left w.c)=u := Subtype.ext hi
    exact hreach ((congrArg (fun x=>ReflTransGen (Arc G w.r w.e0) w.r x) he).mp hh)
  refine ⟨b,hUn,right_unmarked w b,?_,?_⟩
  · intro x
    rw [original_adj_left w]
    constructor
    · rintro ⟨b',rfl,he⟩
      rcases he with he|he
      · have hh : w.e0.symm b'=w.e0.symm b := Subtype.ext (he.symm.trans hb.symm)
        exact congrArg Subtype.val (w.e0.symm.injective hh)
      · exact False.elim (hreach (treeArc_reachable he).1)
    · rintro rfl
      exact ⟨b,rfl,Or.inl hb.symm⟩
  · intro x
    rw [original_adj_right w]
    constructor
    · rintro ⟨a,rfl,he⟩
      rw [hb] at he
      rcases he with he|he
      · exact congrArg Subtype.val he
      · exact False.elim (hreach (treeArc_reachable he).2)
    · rintro rfl
      exact ⟨u,rfl,Or.inl hb.symm⟩

theorem basis_all_active {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hB : Basis (mark G roots)) : activeSet w=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro u
  by_contra hu
  obtain ⟨b,hun,hbn,hlu,hlb⟩ := inactive_pair w u hu
  exact basis_no_pair hB hun hbn hlu hlb

theorem unmarked_one_child_clean {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (u : Left w.c)
    (hu : u∈activeSet w) (hun : Unmarked roots u.val)
    (hone : childDegree (activeSet w) w.r (parentFn w) u=1) :
    ∃ b : Right w.c,∃ a p : V,Clean G u.val b.val a p := by
  have hne : u≠w.r := fun he=>hun i0 (w.r_is_root.symm.trans (congrArg Subtype.val he).symm)
  let S:=activeSet w
  let T:=BipartiteReach.TreeArc (Arc G w.r w.e0) w.r
  let p:=parentFn w u
  have hpu : T p u := (treeArc_iff_parent w p u).mpr ⟨Finset.mem_erase.mpr ⟨hne,hu⟩,rfl⟩
  have hpne : p≠u := fun he=>Nat.ne_of_lt (BipartiteReach.tree_rank_strict hpu)
    (congrArg (BipartiteReach.rank (Arc G w.r w.e0) w.r) he)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hone
  have htz : ∀ x,T u x ↔ x=z := by
    intro x
    change BipartiteReach.TreeArc (Arc G w.r w.e0) w.r u x ↔ x=z
    rw [treeArc_iff_parent]
    have hh : x∈((S.erase w.r).filter (fun v=>parentFn w v=u)) ↔ x=z := by rw [hz,Finset.mem_singleton]
    rw [Finset.mem_filter] at hh
    exact hh
  have huz := (htz z).mpr rfl
  have hzn : z≠w.r := fun he=>BipartiteReach.tree_no_root_in (he ▸ huz)
  have huzne : u≠z := fun he=>Nat.ne_of_lt (BipartiteReach.tree_rank_strict huz)
    (congrArg (BipartiteReach.rank (Arc G w.r w.e0) w.r) he)
  have hpz : p≠z := by
    have hh := (BipartiteReach.tree_rank_strict hpu).trans (BipartiteReach.tree_rank_strict huz)
    exact fun he=>Nat.ne_of_lt hh (congrArg (BipartiteReach.rank (Arc G w.r w.e0) w.r) he)
  let b := w.e0 ⟨u,hne⟩
  let a := w.e0 ⟨z,hzn⟩
  have hb : (w.e0.symm b).val=u := by simp [b]
  have ha : (w.e0.symm a).val=z := by simp [a]
  have hab : a.val≠b.val := by
    intro he
    have he' : a=b := Subtype.ext he
    exact huzne (hb.symm.trans ((congrArg (fun v : Right w.c=>(w.e0.symm v).val) he').symm.trans ha))
  have hum : Mid G u.val a.val b.val := by
    refine ⟨hab,?_⟩
    intro x
    rw [original_adj_left w]
    constructor
    · rintro ⟨c,rfl,he⟩
      rcases he with he|he
      · right
        exact congrArg Subtype.val (w.e0.symm.injective (Subtype.ext (he.symm.trans hb.symm)))
      · left
        exact congrArg Subtype.val (w.e0.symm.injective (Subtype.ext (((htz _).mp he).trans ha.symm)))
    · rintro (rfl|rfl)
      · exact ⟨a,rfl,Or.inr (ha.symm ▸ huz)⟩
      · exact ⟨b,rfl,Or.inl hb.symm⟩
  have hbm : Mid G b.val u.val p.val := by
    refine ⟨fun he=>hpne (Subtype.ext he.symm),?_⟩
    intro x
    rw [original_adj_right w]
    constructor
    · rintro ⟨c,rfl,he⟩
      rw [hb] at he
      rcases he with he|he
      · exact Or.inl (congrArg Subtype.val he)
      · exact Or.inr (congrArg Subtype.val (BipartiteReach.tree_parent_unique he hpu))
    · rintro (rfl|rfl)
      · exact ⟨u,rfl,Or.inl hb.symm⟩
      · exact ⟨p,rfl,Or.inr (hb.symm ▸ hpu)⟩
  have hno : ¬G.Adj a.val p.val := by
    intro he
    obtain ⟨x,hx,he⟩ := (original_adj_right w a p.val).mp he
    have hx' : x=p := Subtype.ext hx.symm
    subst x
    rw [ha] at he
    rcases he with he|he
    · exact hpz he
    · exact hpne (BipartiteReach.tree_parent_unique he huz)
  exact ⟨b,a.val,p.val,⟨left_ne_right u b,(left_ne_right u a).symm,hab,
    fun he=>hpne (Subtype.ext he),left_ne_right p b,(left_ne_right p a).symm,hum,hbm,hno⟩⟩

theorem basis_unmarked_high {V I : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V} {i0 : I}
    (w : OriginalTree G roots i0) (hB : Basis (mark G roots))
    (u : Left w.c) (hun : Unmarked roots u.val) : 3≤nativeDegree G u.val := by
  have hu : u∈activeSet w := by rw [basis_all_active w hB]; exact Finset.mem_univ _
  have hne : u≠w.r := fun he=>hun i0 (w.r_is_root.symm.trans (congrArg Subtype.val he).symm)
  have hh : 0<childDegree (activeSet w) w.r (parentFn w) u := by
    by_contra hn
    obtain ⟨i,hi⟩ := zero_children_leaf w u hu hne (by omega)
    exact hun i hi
  have hno : childDegree (activeSet w) w.r (parentFn w) u≠1 := by
    intro hone
    obtain ⟨b,a,p,h⟩ := unmarked_one_child_clean w u hu hun hone
    exact basis_no_clean hB hun (right_unmarked w b) h
  rw [original_left_degree w u,ite_eq_right hne]
  omega

#print axioms basis_all_active
#print axioms unmarked_one_child_clean
#print axioms basis_unmarked_high
end
end LovaszMin.BipartiteBasis
