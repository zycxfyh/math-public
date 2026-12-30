import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace P088
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The unique native simple walk in an actual tree. -/
noncomputable def treePath (hG : G.IsTree) (u v : V) : G.Walk u v :=
  Classical.choose (hG.existsUnique_path u v)

theorem treePath_isPath (hG : G.IsTree) (u v : V) :
    (treePath hG u v).IsPath :=
  (Classical.choose_spec (hG.existsUnique_path u v)).1

theorem treePath_unique (hG : G.IsTree) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) : p = treePath hG u v :=
  (Classical.choose_spec (hG.existsUnique_path u v)).2 p hp

theorem treePath_length (hG : G.IsTree) (u v : V) :
    (treePath hG u v).length = G.dist u v := by
  apply Nat.le_antisymm
  · obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist u v
    rw [← hp, ← treePath_unique hG p.bypass p.bypass_isPath]
    exact p.length_bypass_le_length
  · exact SimpleGraph.dist_le (treePath hG u v)

def Ancestor (hG : G.IsTree) (r a b : V) : Prop :=
  a ∈ (treePath hG r b).support

theorem root_ancestor (hG : G.IsTree) (r x : V) :
    Ancestor hG r r x := (treePath hG r x).start_mem_support

theorem ancestor_refl (hG : G.IsTree) (r x : V) :
    Ancestor hG r x x := (treePath hG r x).end_mem_support

theorem ancestor_take (hG : G.IsTree) (r : V) {a b : V} (ha : Ancestor hG r a b) :
    (treePath hG r b).takeUntil a ha = treePath hG r a :=
  treePath_unique hG _ ((treePath_isPath hG r b).takeUntil ha)

theorem ancestor_prefix (hG : G.IsTree) (r : V) {a b : V} :
    Ancestor hG r a b ↔ (treePath hG r a).support <+: (treePath hG r b).support := by
  constructor
  · intro ha
    rw [← ancestor_take hG r ha]
    exact (treePath hG r b).support_takeUntil_prefix_support ha
  · intro h
    exact h.subset (treePath hG r a).end_mem_support

theorem ancestor_trans (hG : G.IsTree) (r : V) {a b z : V}
    (hab : Ancestor hG r a b) (hbz : Ancestor hG r b z) :
    Ancestor hG r a z :=
  (ancestor_prefix hG r).mpr (((ancestor_prefix hG r).mp hab).trans ((ancestor_prefix hG r).mp hbz))

theorem ancestor_length_le (hG : G.IsTree) (r : V) {a b : V} (h : Ancestor hG r a b) :
    (treePath hG r a).length ≤ (treePath hG r b).length := by
  rw [← ancestor_take hG r h]
  exact (treePath hG r b).length_takeUntil_le_length h

theorem ancestor_length_lt (hG : G.IsTree) (r : V) {a b : V}
    (h : Ancestor hG r a b) (hne : a ≠ b) :
    (treePath hG r a).length < (treePath hG r b).length := by
  rw [← ancestor_take hG r h]
  exact SimpleGraph.Walk.length_takeUntil_lt_length h hne

theorem ancestor_antisymm (hG : G.IsTree) (r : V) {a b : V}
    (hab : Ancestor hG r a b) (hba : Ancestor hG r b a) : a = b := by
  by_contra hn
  exact (not_lt_of_ge (ancestor_length_le hG r hba)) (ancestor_length_lt hG r hab hn)

/-- Any two initial segments of one list are comparable.
    Small structural lemma to avoid depending on optional list order API. -/
private theorem prefix_compare_aux {A : Type*} (a b : List A) :
    ∀ s t : List A, a ++ s = b ++ t → a <+: b ∨ b <+: a := by
  induction a generalizing b with
  | nil => exact fun s t h => Or.inl ⟨b,rfl⟩
  | cons x a ih =>
    cases b with
    | nil => exact fun s t h => Or.inr ⟨x::a,rfl⟩
    | cons y b =>
      intro s t h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxy,hab⟩ := h
      subst y
      rcases ih b s t hab with ⟨q,hq⟩ | ⟨q,hq⟩
      · exact Or.inl ⟨q,by simp [hq]⟩
      · exact Or.inr ⟨q,by simp [hq]⟩

private theorem prefix_compare {A : Type*} {a b l : List A}
    (ha : a <+: l) (hb : b <+: l) : a <+: b ∨ b <+: a := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact prefix_compare_aux a b s t (hs.trans ht.symm)

theorem ancestor_chain (hG : G.IsTree) (r : V) {a b x : V}
    (ha : Ancestor hG r a x) (hb : Ancestor hG r b x) :
    Ancestor hG r a b ∨ Ancestor hG r b a :=
  (prefix_compare ((ancestor_prefix hG r).mp ha) ((ancestor_prefix hG r).mp hb)).imp
    (ancestor_prefix hG r).mpr (ancestor_prefix hG r).mpr

/-- The resulting actual ancestor partial order; no external ordering on V. -/
noncomputable def rootOrder (hG : G.IsTree) (r : V) : PartialOrder V where
  le := Ancestor hG r
  le_refl := ancestor_refl hG r
  le_trans := fun _ _ _ => ancestor_trans hG r
  le_antisymm := fun _ _ => ancestor_antisymm hG r

/-- Connectedness expressed via actual native walks, not arbitrary sets. -/
def WalkConnected (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S,
    ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ S

theorem native_connected_walk (S : Set V) (h : (G.induce S).Connected) : WalkConnected G S := by
  refine ⟨⟨h.nonempty.some.val,h.nonempty.some.property⟩, ?_⟩
  intro x hx y hy
  let f : G.induce S →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  obtain ⟨p⟩ := h ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨p.map f, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.support_map] at hv
  obtain ⟨w, -, he⟩ := List.mem_map.mp hv
  exact he ▸ w.property

theorem connected_treePath_mem (hG : G.IsTree) {S : Set V}
    (h : WalkConnected G S) {x y v : V} (hx : x ∈ S) (hy : y ∈ S)
    (hv : v ∈ (treePath hG x y).support) : v ∈ S := by
  obtain ⟨p,hp⟩ := h.2 x hx y hy
  rw [← treePath_unique hG p.bypass p.bypass_isPath] at hv
  exact hp v (p.support_bypass_subset_support hv)

end P088
