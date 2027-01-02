import Q810CounterexampleAverage

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators Classical

section Connectivity
variable {V : Type*}

theorem sameComp_mem_left {K : SimpleGraph V} {S : Finset V} {u v : V}
    (h : sameComp K S u v) : u ∈ S := h.choose

theorem sameComp_mem_right {K : SimpleGraph V} {S : Finset V} {u v : V}
    (h : sameComp K S u v) : v ∈ S := h.choose_spec.choose

theorem sameComp_of_mem (K : SimpleGraph V) (S : Finset V) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    sameComp K S u v ↔ (K.induce (S : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h
  · intro h
    exact ⟨hu,hv,h⟩

theorem sameComp_symm {K : SimpleGraph V} {S : Finset V} {u v : V}
    (h : sameComp K S u v) : sameComp K S v u := by
  obtain ⟨hu,hv,h⟩ := h
  exact ⟨hv,hu,h.symm⟩

theorem sameComp_trans {K : SimpleGraph V} {S : Finset V} {u v w : V}
    (h : sameComp K S u v) (k : sameComp K S v w) : sameComp K S u w := by
  obtain ⟨hu,hv,h⟩ := h
  obtain ⟨hv',hw,k⟩ := k
  exact ⟨hu,hw,h.trans k⟩

theorem sameComp_refl {K : SimpleGraph V} {S : Finset V} {u : V}
    (hu : u ∈ S) : sameComp K S u u := ⟨hu,hu,SimpleGraph.Reachable.rfl⟩

theorem reachable_add_edge_cases (K : SimpleGraph V) (x y u v : V) (hxy : x ≠ y) :
    (K ⊔ SimpleGraph.edge x y).Reachable u v ↔
      K.Reachable u v ∨ (K.Reachable u x ∧ K.Reachable y v) ∨
        (K.Reachable u y ∧ K.Reachable x v) := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl SimpleGraph.Reachable.rfl
    | tail _ he ih =>
      rw [SimpleGraph.sup_adj] at he
      rcases he with hk | he
      · rcases ih with h | ⟨h,k⟩ | ⟨h,k⟩
        · exact Or.inl (h.trans hk.reachable)
        · exact Or.inr (Or.inl ⟨h,k.trans hk.reachable⟩)
        · exact Or.inr (Or.inr ⟨h,k.trans hk.reachable⟩)
      · rcases (SimpleGraph.edge_adj _ _ _ _).mp he with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
        · rcases ih with h | ⟨h,_⟩ | ⟨h,_⟩
          · exact Or.inr (Or.inl ⟨h,SimpleGraph.Reachable.rfl⟩)
          · exact Or.inr (Or.inl ⟨h,SimpleGraph.Reachable.rfl⟩)
          · exact Or.inl h
        · rcases ih with h | ⟨h,_⟩ | ⟨h,_⟩
          · exact Or.inr (Or.inr ⟨h,SimpleGraph.Reachable.rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h,SimpleGraph.Reachable.rfl⟩)
  · intro h
    have hle : K ≤ K ⊔ SimpleGraph.edge x y := le_sup_left
    have he : (K ⊔ SimpleGraph.edge x y).Adj x y := by
      rw [SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hxy⟩)
    rcases h with h | ⟨h,k⟩ | ⟨h,k⟩
    · exact h.mono hle
    · exact (h.mono hle).trans (he.reachable.trans (k.mono hle))
    · exact (h.mono hle).trans (he.symm.reachable.trans (k.mono hle))

theorem induce_add_edge (K : SimpleGraph V) (S : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    (K ⊔ SimpleGraph.edge x y).induce (S : Set V) =
      K.induce (S : Set V) ⊔ SimpleGraph.edge (⟨x,hx⟩ : (S : Set V)) ⟨y,hy⟩ := by
  have he (a b : (S : Set V)) :
      (SimpleGraph.edge x y).Adj a.val b.val ↔
      (SimpleGraph.edge (⟨x,hx⟩ : (S : Set V)) ⟨y,hy⟩).Adj a b := by
    rw [SimpleGraph.edge_adj,SimpleGraph.edge_adj]
    simp only [Subtype.ext_iff]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨h, fun e => hn (congrArg Subtype.val e)⟩
    · rintro ⟨h,hn⟩
      exact ⟨h, fun e => hn (Subtype.ext e)⟩
  ext a b
  change (K ⊔ SimpleGraph.edge x y).Adj a.val b.val ↔
    (K.induce (S : Set V) ⊔ SimpleGraph.edge (⟨x,hx⟩ : (S : Set V)) ⟨y,hy⟩).Adj a b
  rw [SimpleGraph.sup_adj,SimpleGraph.sup_adj,he] <;> rfl

theorem induce_add_edge_absent (K : SimpleGraph V) (S : Finset V) (x y : V)
    (h : ¬ (x ∈ S ∧ y ∈ S)) :
    (K ⊔ SimpleGraph.edge x y).induce (S : Set V) = K.induce (S : Set V) := by
  ext a b
  change (K ⊔ SimpleGraph.edge x y).Adj a.val b.val ↔ K.Adj a.val b.val
  rw [SimpleGraph.sup_adj]
  constructor
  · rintro (hk | he)
    · exact hk
    · rcases ((SimpleGraph.edge_adj _ _ _ _).mp he).1 with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact False.elim (h ⟨ha ▸ a.property,hb ▸ b.property⟩)
      · exact False.elim (h ⟨hb ▸ b.property,ha ▸ a.property⟩)
  · exact Or.inl

theorem sameComp_add_edge_cases (K : SimpleGraph V) (S : Finset V) {x y u v : V}
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hxy : x ≠ y) :
    sameComp (K ⊔ SimpleGraph.edge x y) S u v ↔
      sameComp K S u v ∨ (sameComp K S u x ∧ sameComp K S y v) ∨
        (sameComp K S u y ∧ sameComp K S x v) := by
  rw [sameComp_of_mem _ _ hu hv,induce_add_edge K S hx hy]
  rw [reachable_add_edge_cases _ _ _ _ _ (fun e => hxy (congrArg Subtype.val e))]
  rw [sameComp_of_mem K S hu hv,sameComp_of_mem K S hu hx,
    sameComp_of_mem K S hy hv,sameComp_of_mem K S hu hy,sameComp_of_mem K S hx hv]

theorem sameComp_add_edge_change (K : SimpleGraph V) (S : Finset V) {x y u v : V}
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S) (hxy : x ≠ y) :
    ¬ (sameComp K S u v ↔ sameComp (K ⊔ SimpleGraph.edge x y) S u v) ↔
      ¬ sameComp K S x y ∧
      ((sameComp K S x u ∧ sameComp K S y v) ∨
        (sameComp K S x v ∧ sameComp K S y u)) := by
  rw [sameComp_add_edge_cases K S hx hy hu hv hxy]
  constructor
  · intro h
    have hn : ¬ sameComp K S u v := fun hc => h ⟨fun _ => Or.inl hc,fun _ => hc⟩
    have hd : (sameComp K S u x ∧ sameComp K S y v) ∨
        (sameComp K S u y ∧ sameComp K S x v) := by
      by_contra hn'
      exact h ⟨Or.inl,fun hc => hc.elim id (fun h => False.elim (hn' h))⟩
    refine ⟨?_,?_⟩
    · intro hxy'
      rcases hd with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact hn (sameComp_trans ha (sameComp_trans hxy' hb))
      · exact hn (sameComp_trans ha (sameComp_trans (sameComp_symm hxy') hb))
    · exact hd.elim (fun ⟨ha,hb⟩ => Or.inl ⟨sameComp_symm ha,hb⟩)
        (fun ⟨ha,hb⟩ => Or.inr ⟨hb,sameComp_symm ha⟩)
  · rintro ⟨hsep,hcross⟩ he
    rcases hcross with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hc := he.mpr (Or.inr (Or.inl ⟨sameComp_symm ha,hb⟩))
      exact hsep (sameComp_trans ha (sameComp_trans hc (sameComp_symm hb)))
    · have hc := he.mpr (Or.inr (Or.inr ⟨sameComp_symm hb,ha⟩))
      exact hsep (sameComp_trans ha (sameComp_trans (sameComp_symm hc) (sameComp_symm hb)))

end Connectivity

section Count
variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def retainedComponent (K : SimpleGraph V) (S : Finset V) (x : V) : Finset V := by
  classical
  exact S.filter (fun u => sameComp K S x u)

theorem mem_retainedComponent (K : SimpleGraph V) (S : Finset V) (x u : V) :
    u ∈ retainedComponent K S x ↔ sameComp K S x u := by
  classical
  simp only [retainedComponent,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨sameComp_mem_right h,h⟩⟩

theorem card_retainedComponent (K : SimpleGraph V) (S : Finset V) (x : V) :
    (retainedComponent K S x).card = compSize K S x := by
  classical
  rfl

theorem retainedComponent_disjoint (K : SimpleGraph V) (S : Finset V) (x y : V)
    (h : ¬ sameComp K S x y) :
    Disjoint (retainedComponent K S x) (retainedComponent K S y) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  rw [mem_retainedComponent] at hu hv
  exact h (sameComp_trans hu (sameComp_symm hv))

theorem query_sameComp (K : SimpleGraph V) (q : Q810.Query V) :
    Q810.connected K q ↔ sameComp K q.kept q.left q.right :=
  (sameComp_of_mem K q.kept q.left_mem q.right_mem).symm

theorem add_edge_mismatch_iff (K : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (q : Q810.Query V) :
    q ∈ Q810.mismatches K (K ⊔ SimpleGraph.edge x y) ↔
      x ∈ q.kept ∧ y ∈ q.kept ∧ ¬ sameComp K q.kept x y ∧
        ((sameComp K q.kept x q.left ∧ sameComp K q.kept y q.right) ∨
         (sameComp K q.kept x q.right ∧ sameComp K q.kept y q.left)) := by
  classical
  by_cases h : x ∈ q.kept ∧ y ∈ q.kept
  · rw [Q810.mem_mismatches,query_sameComp,query_sameComp,
      sameComp_add_edge_change K q.kept h.1 h.2 q.left_mem q.right_mem hxy]
    simp [h.1,h.2]
  · have he := induce_add_edge_absent K q.kept x y h
    rw [Q810.mem_mismatches]
    unfold Q810.connected
    rw [he]
    exact ⟨fun hn => False.elim (hn Iff.rfl),fun hc => False.elim (h ⟨hc.1,hc.2.1⟩)⟩

def orderedPairQuery (S : Finset V) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : Q810.Query V :=
  if h : u < v then ⟨(u,v,S),h,hu,hv⟩
  else ⟨(v,u,S),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne),hv,hu⟩

theorem orderedPairQuery_kept (S : Finset V) (u v : V)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    (orderedPairQuery S u v hu hv hne).kept = S := by
  by_cases h : u < v <;> simp [orderedPairQuery,h,Q810.Query.kept]

theorem add_edge_fixed_count (K : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (S : Finset V) (hx : x ∈ S) (hy : y ∈ S) :
    ((Q810.mismatches K (K ⊔ SimpleGraph.edge x y)).filter (fun q => q.kept = S)).card =
      if sameComp K S x y then 0 else compSize K S x * compSize K S y := by
  classical
  let M := (Q810.mismatches K (K ⊔ SimpleGraph.edge x y)).filter (fun q => q.kept = S)
  by_cases hc : sameComp K S x y
  · have hm : M = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
      have hh := (add_edge_mismatch_iff K x y hxy q).mp hm
      rw [he] at hh
      exact hh.2.2.1 hc
    change M.card = _
    rw [hm]
    simp [hc]
  · simp only [if_neg hc]
    let X := retainedComponent K S x
    let Y := retainedComponent K S y
    have hd : Disjoint X Y := retainedComponent_disjoint K S x y hc
    have hn : ∀ p ∈ X ×ˢ Y, p.1 ≠ p.2 := by
      intro p hp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
      exact (Finset.disjoint_left.mp hd) ha (h.symm ▸ hb)
    have memX : ∀ (u : V), u ∈ X ↔ sameComp K S x u := mem_retainedComponent K S x
    have memY : ∀ (u : V), u ∈ Y ↔ sameComp K S y u := mem_retainedComponent K S y
    have hu : ∀ p ∈ X ×ˢ Y, p.1 ∈ S := fun p hp =>
      sameComp_mem_right ((memX _).mp (Finset.mem_product.mp hp).1)
    have hv : ∀ p ∈ X ×ˢ Y, p.2 ∈ S := fun p hp =>
      sameComp_mem_right ((memY _).mp (Finset.mem_product.mp hp).2)
    let pack (p : V × V) (hp : p ∈ X ×ˢ Y) : Q810.Query V :=
      orderedPairQuery S p.1 p.2 (hu p hp) (hv p hp) (hn p hp)
    have hcard : (X ×ˢ Y).card = M.card := by
      refine Finset.card_bij pack ?_ ?_ ?_
      · intro p hp
        have ha := (memX _).mp (Finset.mem_product.mp hp).1
        have hb := (memY _).mp (Finset.mem_product.mp hp).2
        have hk : (pack p hp).kept = S := orderedPairQuery_kept _ _ _ _ _ _
        refine Finset.mem_filter.mpr ⟨(add_edge_mismatch_iff K x y hxy _).mpr ?_,hk⟩
        rw [hk]
        refine ⟨hx,hy,hc,?_⟩
        by_cases h : p.1 < p.2
        · exact Or.inl (by simpa [pack,orderedPairQuery,h,Q810.Query.left,Q810.Query.right] using And.intro ha hb)
        · exact Or.inr (by simpa [pack,orderedPairQuery,h,Q810.Query.left,Q810.Query.right] using And.intro ha hb)
      · intro p hp q hq he
        have hl := congrArg Q810.Query.left he
        have hr := congrArg Q810.Query.right he
        by_cases h₁ : p.1 < p.2 <;> by_cases h₂ : q.1 < q.2 <;>
          simp [pack,orderedPairQuery,h₁,h₂,Q810.Query.left,Q810.Query.right] at hl hr
        · exact Prod.ext hl hr
        · have hpX := (Finset.mem_product.mp hp).1
          have hqY := (Finset.mem_product.mp hq).2
          exact False.elim ((Finset.disjoint_left.mp hd) hpX (hl.symm ▸ hqY))
        · have hpX := (Finset.mem_product.mp hp).1
          have hqY := (Finset.mem_product.mp hq).2
          exact False.elim ((Finset.disjoint_left.mp hd) hpX (hr.symm ▸ hqY))
        · exact Prod.ext hr hl
      · intro q hq
        obtain ⟨hm,hkeep⟩ := Finset.mem_filter.mp hq
        have hh := (add_edge_mismatch_iff K x y hxy q).mp hm
        have hcross := hh.2.2.2
        rw [hkeep] at hcross
        rcases hcross with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · let p := (q.left,q.right)
          have hp : p ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨(memX _).mpr ha,(memY _).mpr hb⟩
          refine ⟨p,hp,Q810.Query.ext_data ?_ ?_ ?_⟩
          · simp only [pack,p,Prod.fst,Prod.snd,orderedPairQuery,dif_pos q.ordered] <;> rfl
          · simp only [pack,p,Prod.fst,Prod.snd,orderedPairQuery,dif_pos q.ordered] <;> rfl
          · exact (orderedPairQuery_kept _ _ _ _ _ _).trans hkeep.symm
        · let p := (q.right,q.left)
          have hp : p ∈ X ×ˢ Y := Finset.mem_product.mpr ⟨(memX _).mpr ha,(memY _).mpr hb⟩
          refine ⟨p,hp,Q810.Query.ext_data ?_ ?_ ?_⟩
          · simp only [pack,p,Prod.fst,Prod.snd,orderedPairQuery,dif_neg (not_lt_of_ge q.ordered.le)] <;> rfl
          · simp only [pack,p,Prod.fst,Prod.snd,orderedPairQuery,dif_neg (not_lt_of_ge q.ordered.le)] <;> rfl
          · exact (orderedPairQuery_kept _ _ _ _ _ _).trans hkeep.symm
    change M.card = _
    rw [← hcard,Finset.card_product]
    exact congrArg₂ Nat.mul (card_retainedComponent K S x) (card_retainedComponent K S y)

theorem add_edge_distance_count (K : SimpleGraph V) (x y : V) (hxy : x ≠ y) :
    Q810.distance K (K ⊔ SimpleGraph.edge x y) =
      ((Finset.univ \ ({x,y} : Finset V)).powerset.sum (fun T =>
        if sameComp K ({x,y} ∪ T) x y then 0
        else compSize K ({x,y} ∪ T) x * compSize K ({x,y} ∪ T) y)) := by
  classical
  let U := (Finset.univ : Finset V) \ ({x,y} : Finset V)
  let M := Q810.mismatches K (K ⊔ SimpleGraph.edge x y)
  let part (T : Finset V) := M.filter (fun q => q.kept = {x,y} ∪ T)
  have he : U.powerset.biUnion part = M := by
    ext q
    constructor
    · intro h
      obtain ⟨T,_,hq⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hq).1
    · intro hq
      have h := (add_edge_mismatch_iff K x y hxy q).mp hq
      let T := q.kept \ ({x,y} : Finset V)
      have ht : T ⊆ U := by
        intro t ht
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp ht).2⟩
      have hk : q.kept = {x,y} ∪ T := by
        ext u
        simp only [T,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro hu
          by_cases hx : u=x
          · exact Or.inl (Or.inl hx)
          · by_cases hy : u=y
            · exact Or.inl (Or.inr hy)
            · exact Or.inr ⟨hu,fun h => h.elim hx hy⟩
        · rintro ((rfl | rfl) | ⟨hu,_⟩)
          · exact h.1
          · exact h.2.1
          · exact hu
      exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_powerset.mpr ht,Finset.mem_filter.mpr ⟨hq,hk⟩⟩
  have hd : (↑U.powerset : Set (Finset V)).PairwiseDisjoint part := by
    intro A hA B hB hne
    change Disjoint (part A) (part B)
    rw [Finset.disjoint_left]
    intro q hqA hqB
    have ha := (Finset.mem_filter.mp hqA).2
    have hb := (Finset.mem_filter.mp hqB).2
    have hab := ha.symm.trans hb
    have hAsub := Finset.mem_powerset.mp hA
    have hBsub := Finset.mem_powerset.mp hB
    apply hne
    ext z
    constructor
    · intro hz
      have hh : z ∈ ({x,y} : Finset V) ∪ B := by rw [← hab]; exact Finset.mem_union.mpr (Or.inr hz)
      exact (Finset.mem_union.mp hh).elim
        (fun hp => False.elim ((Finset.mem_sdiff.mp (hAsub hz)).2 hp)) id
    · intro hz
      have hh : z ∈ ({x,y} : Finset V) ∪ A := by rw [hab]; exact Finset.mem_union.mpr (Or.inr hz)
      exact (Finset.mem_union.mp hh).elim
        (fun hp => False.elim ((Finset.mem_sdiff.mp (hBsub hz)).2 hp)) id
  change M.card = _
  rw [← he,Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro T hT
  exact add_edge_fixed_count K x y hxy _ (by simp) (by simp)

theorem add_edge_distance_normalized (K : SimpleGraph V) (x y : V) (hxy : x ≠ y) :
    normDistance K (K ⊔ SimpleGraph.edge x y) =
      condAvg {x,y} ∅ (fun S =>
        if sameComp K S x y then 0
        else (compSize K S x : ℚ) * (compSize K S y : ℚ)) := by
  classical
  have hs : ({x,y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hc : ((Finset.univ : Finset V) \ ({x,y} : Finset V)).card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset hs]
    simp [hxy]
  unfold normDistance condAvg avg
  rw [Finset.union_empty, hc, add_edge_distance_count K x y hxy]
  rw [Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  split <;> simp_all

theorem delete_add_edge_original (G : SimpleGraph V) (x y : V)
    (h : G.Adj x y) : (G \ SimpleGraph.edge x y) ⊔ SimpleGraph.edge x y = G := by
  ext u v
  rw [SimpleGraph.sup_adj,SimpleGraph.sdiff_adj]
  have he : (SimpleGraph.edge x y).Adj u v → G.Adj u v := by
    intro he
    rcases ((SimpleGraph.edge_adj _ _ _ _).mp he).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  constructor
  · exact fun hc => hc.elim And.left he
  · intro ha
    by_cases hb : (SimpleGraph.edge x y).Adj u v
    · exact Or.inr hb
    · exact Or.inl ⟨ha,hb⟩

theorem toggle_identity : ToggleIdentityGoal := by
  intro n G x y hxy
  classical
  unfold toggleExpected
  by_cases h : G.Adj x y
  · simp only [Q810.edgeToggle, h, if_pos]
    have he := delete_add_edge_original G x y h
    have hn := add_edge_distance_normalized (G \ SimpleGraph.edge x y) x y hxy
    rw [he] at hn
    unfold normDistance at hn ⊢
    rw [Q810.dominance_distance_symm G]
    exact hn
  · simp only [Q810.edgeToggle, h, if_neg]
    exact add_edge_distance_normalized G x y hxy

end Count
end Q810.Counterexample
