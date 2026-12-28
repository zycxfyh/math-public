import LovaszBipartitePairing
import LovaszBipartiteFlip

namespace LovaszMin.BipartiteStructure
open Classical Relation BipartitePairing
noncomputable section

/-- Expand the reference pairs and a relation on their left endpoints into
a genuine SimpleGraph on the original vertices. -/
def selectGraph {V : Type*} (c : V → Bool) (r : Left c)
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop) : SimpleGraph V where
  Adj u v := ∃ (a : Left c) (b : Right c),
    ((u = a.val ∧ v = b.val) ∨ (v = a.val ∧ u = b.val)) ∧
    (a = (e0.symm b).val ∨ T a (e0.symm b).val)
  symm := by
    constructor
    rintro u v ⟨a,b,h,ht⟩
    exact ⟨a,b,h.symm,ht⟩
  loopless := by
    constructor
    rintro u ⟨a,b,h,_⟩
    have hab : a.val = b.val := by rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> exact ha.symm.trans hb
    have hc := a.property
    rw [hab,b.property] at hc
    contradiction

theorem select_adj_iff {V : Type*} {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (a : Left c) (b : Right c) :
    (selectGraph c r e0 T).Adj a.val b.val ↔
      a = (e0.symm b).val ∨ T a (e0.symm b).val := by
  constructor
  · rintro ⟨a',b',h,ht⟩
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have hA : a = a' := Subtype.ext ha
      have hB : b = b' := Subtype.ext hb
      simpa [hA,hB] using ht
    · have hc := b.property
      rw [ha,a'.property] at hc
      contradiction
  · intro h
    exact ⟨a,b,Or.inl ⟨rfl,rfl⟩,h⟩

theorem select_le {V : Type*} {G : SimpleGraph V} {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (h0 : ∀ a, G.Adj a.val.val (e0 a).val)
    (hT : T ≤ Arc G r e0) :
    selectGraph c r e0 T ≤ G := by
  rintro u v ⟨a,b,h,ht⟩
  have hab : G.Adj a.val b.val := by
    rcases ht with he | ha
    · have hh := h0 (e0.symm b)
      rwa [e0.apply_symm_apply,←he] at hh
    · obtain ⟨_,hv,he⟩ := hT a _ ha
      have heq : (⟨(e0.symm b).val,hv⟩ : BipartiteFlip.Away r) = e0.symm b := rfl
      rw [heq,e0.apply_symm_apply] at he
      exact he
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simpa [ha,hb] using hab
  · simpa [ha,hb] using hab.symm

theorem select_mono {V : Type*} {c : V → Bool} {r : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) {T U : Left c → Left c → Prop}
    (hTU : T ≤ U) : selectGraph c r e0 T ≤ selectGraph c r e0 U := by
  rintro u v ⟨a,b,h,ht⟩
  exact ⟨a,b,h,ht.imp id (hTU _ _)⟩

/-- Native Mathlib constructs the perfect matching from an equivalence of
the two disjoint retained sides. This proof does not define an alternative
matching checker. -/
theorem nativePerfect_of_sideEquiv {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (Z : Finset V) (e : LeftRet c Z ≃ RightRet c Z)
    (h : ∀ u, G.Adj u.val (e u).val) : NativePerfect G Z := by
  let A : Set V := {v | c v = true ∧ v ∉ Z}
  let B : Set V := {v | c v = false ∧ v ∉ Z}
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v ha hb
    change c v = true ∧ v ∉ Z at ha
    change c v = false ∧ v ∉ Z at hb
    rw [ha.1] at hb
    exact Bool.noConfusion hb.1
  obtain ⟨M,hM,hm⟩ := SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := G) (s := A) (t := B) hd e h
  apply (nativePerfect_iff_subgraphMatching G Z).mpr
  refine ⟨M, ?_, hm⟩
  rw [hM]
  ext v
  cases hc : c v <;> simp [A,B,hc]

/-- Any compatible equivalence of the reference complement domains lifts
to a perfect matching of the original selected subgraph minus s. -/
theorem selected_perfect {V : Type*} {c : V → Bool} {r s : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (e : BipartiteFlip.Away s ≃ BipartiteFlip.Away r)
    (he : BipartiteFlip.Compatible T e) :
    NativePerfect (selectGraph c r e0 T) {s.val} := by
  let e' : LeftRet c {s.val} ≃ RightRet c {s.val} :=
    (leftRootEquiv c s).symm.trans ((e.trans e0).trans (rightRootEquiv c s).symm)
  apply nativePerfect_of_sideEquiv {s.val} e'
  intro a
  let x := (leftRootEquiv c s).symm a
  have h := he x
  let b := e0 (e x)
  change (selectGraph c r e0 T).Adj x.val.val b.val
  apply (select_adj_iff e0 T x.val b).mpr
  have hb : e0.symm b = e x := by simp [b]
  rw [hb]
  exact h.imp Eq.symm id

theorem selected_perfect_of_reach {V : Type*} {c : V → Bool} {r s : Left c}
    (e0 : BipartiteFlip.Away r ≃ Right c) (T : Left c → Left c → Prop)
    (rank : Left c → Nat) (hRank : ∀ u v, T u v → rank u < rank v)
    (h : ReflTransGen T r s) : NativePerfect (selectGraph c r e0 T) {s.val} := by
  obtain ⟨e,he,_⟩ := BipartiteFlip.ranked_reach_matching T rank hRank h
  exact selected_perfect e0 T e he

theorem nativePerfect_mono {V : Type*} {G H : SimpleGraph V} {Z : Finset V}
    (hle : G ≤ H) (h : NativePerfect G Z) : NativePerfect H Z := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,hP.1,(fun a b he => ⟨(hP.2.1 a b he).1,(hP.2.1 a b he).2.1,
    hle ((hP.2.1 a b he).2.2)⟩),hP.2.2⟩

/-- Native edge-minimality forces equality with every admissible spanning
subgraph, for arbitrary finite or infinite families of singleton tests. -/
theorem minimal_spanning_eq {V I : Type*} {G H : SimpleGraph V}
    (Z : I → Finset V)
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) (Z i))
    (hle : H ≤ G) (ha : ∀ i, NativePerfect H (Z i)) : G = H := by
  classical
  apply le_antisymm ?_ hle
  intro a b hab
  by_contra hn
  obtain ⟨i,hi⟩ := hm a b hab
  apply hi
  apply nativePerfect_mono ?_ (ha i)
  intro u v hu
  refine ⟨hle hu,?_⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hn hu
  · exact hn hu.symm

/-- Main structural equality for the actual native graph. The reference
matching at r and the other deletion tests orient the original bipartition.
No graph enumeration or distinct-root assumption. -/
theorem original_tree_eq {V I : Type*} [Finite V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r : Left c) {P : V → V → Prop} (h0 : NativePairing G {r.val} P)
    (roots : I → Left c) (ha : ∀ i, NativePerfect G {(roots i).val})
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) {(roots i).val}) :
    G = selectGraph c r (rootEquiv hc r h0)
      (BipartiteReach.TreeArc (Arc G r (rootEquiv hc r h0)) r) := by
  let e0 := rootEquiv hc r h0
  let D := Arc G r e0
  let T := BipartiteReach.TreeArc D r
  apply minimal_spanning_eq (fun i => {(roots i).val}) hm
  · exact select_le e0 T (rootEquiv_adj hc r h0) (fun _ _ he => BipartiteReach.tree_edge he)
  · intro i
    obtain ⟨Q,hQ⟩ := ha i
    have hr := root_reachable hc r (roots i) h0 hQ
    have ht := (BipartiteReach.tree_preserves_reach D r (roots i)).mp hr
    exact selected_perfect_of_reach e0 T (BipartiteReach.rank D r)
      (fun _ _ h => BipartiteReach.tree_rank_strict h) ht

#print axioms nativePerfect_of_sideEquiv
#print axioms selected_perfect_of_reach
#print axioms minimal_spanning_eq
#print axioms original_tree_eq
end
end LovaszMin.BipartiteStructure
