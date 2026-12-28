import LovaszBipartiteLeaves
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace LovaszMin.BipartiteNativeTree
open Relation Classical BipartitePairing BipartiteStructure

/-- Undirected graph underlying the parent arcs; no bespoke graph type. -/
def undirected {A : Type*} (D : A → A → Prop) (hloop : ∀ u, ¬ D u u) : SimpleGraph A where
  Adj u v := D u v ∨ D v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (hloop u) (hloop u)⟩

theorem undirected_isTree {A : Type*} (D : A → A → Prop) (r : A)
    (hloop : ∀ u, ¬D u u) (hroot : ∀ u, ¬D u r)
    (hpar : ∀ a b v, D a v → D b v → a = b)
    (hreach : ∀ v, ReflTransGen D r v) :
    (undirected D hloop).IsTree := by
  classical
  let G := undirected D hloop
  apply SimpleGraph.isTree_of_minimal_connected
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    refine ⟨r, fun w => ?_⟩
    exact (G.reachable_iff_reflTransGen r w).mpr
      (ReflTransGen.mono (fun _ _ h => Or.inl h) r w (hreach w))
  · intro H hH hle
    let E (u v : A) := D u v ∧ H.Adj u v
    have hE (v : A) : ReflTransGen E r v := by
      have hr := (H.reachable_iff_reflTransGen r v).mp (hH r v)
      induction hr with
      | refl => exact .refl
      | @tail u w hu huw ih =>
        rcases hle huw with hd | hd
        · exact ih.tail ⟨hd,huw⟩
        · cases ih with
          | refl => exact False.elim (hroot w hd)
          | @tail a u hprev ha =>
            have he := hpar a w u ha.1 hd
            exact he ▸ hprev
    have harc (u v : A) (h : D u v) : H.Adj u v := by
      have hh := hE v
      cases hh with
      | refl => exact False.elim (hroot u h)
      | @tail a v _ ha =>
        have he := hpar a u v ha.1 h
        exact he ▸ ha.2
    intro u v h
    rcases h with h | h
    · exact harc u v h
    · exact (harc v u h).symm

abbrev Active {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) :=
  {a : Left w.c // ReflTransGen (Arc G w.r w.e0) w.r a}

def activeArc {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (u v : Active w) : Prop :=
  BipartiteReach.TreeArc (Arc G w.r w.e0) w.r u.val v.val

theorem active_loopless {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) (u : Active w) : ¬activeArc w u u := by
  intro he
  exact (Nat.lt_irrefl _) (BipartiteReach.tree_rank_strict he)

def activeTree {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) : SimpleGraph (Active w) :=
  undirected (activeArc w) (active_loopless w)

theorem treeArc_reachable {A : Type*} {D : A → A → Prop} {r u v : A}
    (h : BipartiteReach.TreeArc D r u v) :
    ReflTransGen D r u ∧ ReflTransGen D r v := by
  obtain ⟨hv,he⟩ := h
  exact ⟨he.symm ▸ (BipartiteReach.parent_spec hv).2.1,hv.1⟩

theorem activeTree_isTree {V I : Type*} {G : SimpleGraph V} {roots : I → V} {i0 : I}
    (w : OriginalTree G roots i0) : (activeTree w).IsTree := by
  let r : Active w := ⟨w.r,.refl⟩
  apply undirected_isTree (activeArc w) r (active_loopless w)
  · intro u hu
    exact BipartiteReach.tree_no_root_in hu
  · intro a b v ha hb
    exact Subtype.ext (BipartiteReach.tree_parent_unique ha hb)
  · intro v
    have hv := (BipartiteReach.tree_preserves_reach _ _ _).mp v.property
    have go {a : Left w.c} (h : ReflTransGen (BipartiteReach.TreeArc (Arc G w.r w.e0) w.r) w.r a)
        : ∀ ha : ReflTransGen (Arc G w.r w.e0) w.r a,
          ReflTransGen (activeArc w) r ⟨a,ha⟩ := by
      induction h with
      | refl => intro _; exact .refl
      | @tail u z hu hstep ih =>
        intro hz
        exact (ih (treeArc_reachable hstep).1).tail hstep
    exact go hv v.property

#print axioms undirected_isTree
#print axioms activeTree_isTree
end LovaszMin.BipartiteNativeTree
