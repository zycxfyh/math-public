import LovaszBipartiteStructure

namespace LovaszMin.BipartiteStructure
open Classical Relation BipartitePairing
noncomputable section

theorem reach_avoid_leaf {A : Type*} {T : A → A → Prop} {r s v : A}
    (h : ReflTransGen T r s) (hleaf : ∀ w, ¬T v w) (hs : s ≠ v) :
    ReflTransGen (fun a b => T a b ∧ b ≠ v) r s := by
  induction h with
  | refl => exact .refl
  | @tail u w hu huw ih =>
    have hun : u ≠ v := fun he => hleaf w (he ▸ huw)
    exact (ih hun).tail ⟨huw,hs⟩

/-- In a native edge-minimal graph the selected outward parent tree cannot
contain a non-root leaf outside the declared deletion roots. -/
theorem original_leaf_marked {V I : Type*} [Finite V] (G : SimpleGraph V)
    (c : V → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r : Left c) {P : V → V → Prop} (h0 : NativePairing G {r.val} P)
    (roots : I → Left c) (ha : ∀ i, NativePerfect G {(roots i).val})
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) {(roots i).val})
    (v : Left c)
    (hv : ReflTransGen (Arc G r (rootEquiv hc r h0)) r v) (hne : v ≠ r)
    (hleaf : ∀ w, ¬BipartiteReach.TreeArc (Arc G r (rootEquiv hc r h0)) r v w) :
    ∃ i, roots i = v := by
  classical
  by_contra hn
  let e0 := rootEquiv hc r h0
  let D := Arc G r e0
  let T := BipartiteReach.TreeArc D r
  let U (a b : Left c) := T a b ∧ b ≠ v
  have hsel := original_tree_eq G c hc r h0 roots ha hm
  have hU : G = selectGraph c r e0 U := by
    apply minimal_spanning_eq (fun i => {(roots i).val}) hm
    · exact select_le e0 U (rootEquiv_adj hc r h0)
        (fun _ _ he => BipartiteReach.tree_edge he.1)
    · intro i
      obtain ⟨Q,hQ⟩ := ha i
      have ht := (BipartiteReach.tree_preserves_reach D r (roots i)).mp
        (root_reachable hc r (roots i) h0 hQ)
      have hreach : ReflTransGen U r (roots i) :=
        reach_avoid_leaf ht hleaf (fun hh => hn ⟨i,hh⟩)
      exact selected_perfect_of_reach e0 U (BipartiteReach.rank D r)
        (fun _ _ he => BipartiteReach.tree_rank_strict he.1) hreach
  let p := BipartiteReach.parent D r v ⟨hv,hne⟩
  have hp : T p v := ⟨⟨hv,hne⟩,rfl⟩
  have hpne : p ≠ v := fun he => Nat.ne_of_lt (BipartiteReach.tree_rank_strict hp) (congrArg (BipartiteReach.rank D r) he)
  let b := e0 (⟨v,hne⟩ : BipartiteFlip.Away r)
  have hb : (e0.symm b).val = v := by simp [b]
  have hAdj : G.Adj p.val b.val := by
    rw [hsel]
    apply (select_adj_iff e0 T p b).mpr
    rw [hb]
    exact Or.inr hp
  rw [hU] at hAdj
  have hh := (select_adj_iff e0 U p b).mp hAdj
  rw [hb] at hh
  rcases hh with he | he
  · exact hpne he
  · exact he.2 rfl

/-- Lift the core equality and leaf condition to every original singleton
deletion family and a native bipartition, orienting its sides by root i0. -/
structure OriginalTree {V I : Type*} (G : SimpleGraph V) (roots : I → V) (i0 : I) where
  c : V → Bool
  cross : ∀ u v, G.Adj u v → c u ≠ c v
  r : Left c
  r_is_root : r.val = roots i0
  root_left : ∀ i, c (roots i) = true
  e0 : BipartiteFlip.Away r ≃ Right c
  base_adj : ∀ u, G.Adj u.val.val (e0 u).val
  graph_eq : G = selectGraph c r e0 (BipartiteReach.TreeArc (Arc G r e0) r)
  roots_reach : ∀ i, ReflTransGen (Arc G r e0) r (⟨roots i,root_left i⟩ : Left c)
  leaves_marked : ∀ v, ReflTransGen (Arc G r e0) r v → v ≠ r →
    (∀ w, ¬BipartiteReach.TreeArc (Arc G r e0) r v w) →
    ∃ i, roots i = v.val

theorem original_tree {V I : Type*} [Finite V] (G : SimpleGraph V) (roots : I → V) (i0 : I)
    (hb : NativeBipartite G)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching) :
    Nonempty (OriginalTree G roots i0) := by
  obtain ⟨c,hc⟩ := hb
  let col (v : V) := c v == c (roots i0)
  have hc' : ∀ u v, G.Adj u v → col u ≠ col v := by
    intro u v h
    have hh := hc u v h
    cases hu : c u <;> cases hv : c v <;> cases hr : c (roots i0) <;>
      simp_all [col]
  let r : Left col := ⟨roots i0,by simp [col]⟩
  have ha' (i : I) : NativePerfect G {roots i} :=
    (nativePerfect_iff_subgraphMatching _ _).mpr (ha i)
  have hm' : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) {roots i} := by
    intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    exact ⟨i,fun hp => hi ((nativePerfect_iff_subgraphMatching _ _).mp hp)⟩
  obtain ⟨P,hP⟩ := ha' i0
  have hside (i : I) : col (roots i) = true := by
    obtain ⟨Q,hQ⟩ := ha' i
    exact roots_same_color hc' r (roots i) hP hQ
  let rs (i : I) : Left col := ⟨roots i,hside i⟩
  let e0 := rootEquiv hc' r hP
  refine ⟨⟨col,hc',r,rfl,hside,e0,rootEquiv_adj hc' r hP,?_,?_,?_⟩⟩
  · exact original_tree_eq G col hc' r hP rs ha' hm'
  · intro i
    obtain ⟨Q,hQ⟩ := ha' i
    exact root_reachable hc' r (rs i) hP hQ
  · intro v hv hn hl
    obtain ⟨i,hi⟩ := original_leaf_marked G col hc' r hP rs ha' hm' v hv hn hl
    exact ⟨i,congrArg Subtype.val hi⟩

#print axioms original_leaf_marked
#print axioms original_tree
end
end LovaszMin.BipartiteStructure
