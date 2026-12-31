/- STATIC, uncompiled. Source semantics from Formal Conjectures
   b6fe7d859c0423d83266ac31f855021101e0bb55,
   ChudnovskySeymourSullivan.lean L67,73–74 (Apache-2.0).
   Unbounded native TransGen, not a bounded path search. -/
import FCSullivanGraphGammaBudget
namespace FCSullivanGraph
open Finset
variable {V : Type*}

def OriginalAcyclic (G : Digraph V) : Prop :=
  ∀ v, ¬ Relation.TransGen G.Adj v v

def originalDeleteArcs (G : Digraph V) (F : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u,v) ∉ F

theorem original_delete_adj (G : Digraph V) (F : Finset (V × V)) (u v : V) :
    (originalDeleteArcs G F).Adj u v ↔ G.Adj u v ∧ (u,v) ∉ F := Iff.rfl

theorem acyclic_empty_deletion {G : Digraph V} (h : OriginalAcyclic G) :
    OriginalAcyclic (originalDeleteArcs G ∅) := by
  intro a hp
  exact h a (Relation.TransGen.mono
    (fun x y (he : (originalDeleteArcs G ∅).Adj x y) => he.1) a a hp)

/-- A positive path in a nondecreasing level relation cannot lower the level. -/
theorem nondecreasing_path (R : V → V → Prop) (l : V → Nat)
    (hmono : ∀ a b, R a b → l a ≤ l b) {a b : V}
    (hp : Relation.TransGen R a b) : l a ≤ l b := by
  induction hp with
  | single he => exact hmono _ _ he
  | tail _ he ih => exact ih.trans (hmono _ _ he)

/-- If both endpoints have the same level, each individual edge of the
    positive path lies entirely at that level. -/
theorem path_at_level (R : V → V → Prop) (l : V → Nat)
    (hmono : ∀ a b, R a b → l a ≤ l b) {a b : V}
    (hp : Relation.TransGen R a b) (k : Nat) :
    l a=k → l b=k →
    Relation.TransGen (fun x y => l x=k ∧ l y=k ∧ R x y) a b := by
  induction hp with
  | single he =>
    intro ha hb
    exact .single ⟨ha,hb,he⟩
  | @tail b c hpre he ih =>
    intro ha hc
    have hab := nondecreasing_path R l hmono hpre
    have hbc := hmono b c he
    have hb : l b=k := by omega
    exact (ih ha hb).tail ⟨hb,hc,he⟩

/-- Subtype lifting does not invent any paths: all original vertices of
    the relation must belong to the finite induced vertex set. -/
theorem subtype_path_lift (S : Finset V) (R : V → V → Prop) (T : S → S → Prop)
    (hlocal : ∀ a b : S, R a.val b.val → T a b) {a b : V}
    (hp : Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ R x y) a b) :
    ∀ (ha : a ∈ S) (hb : b ∈ S), Relation.TransGen T ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction hp with
  | single he =>
    intro ha hb
    exact .single (hlocal ⟨_,ha⟩ ⟨_,hb⟩ he.2.2)
  | @tail b c _ he ih =>
    intro ha hc
    exact (ih ha he.1).tail (hlocal ⟨b,he.1⟩ ⟨c,hc⟩ he.2.2)

/-- Arc endpoints are embedded using the actual subtype values.
    Distinct pairs remain distinct; this preserves deletion-set size. -/
def arcEmbedding (S : Finset V) : S × S ↪ V × V where
  toFun p := (p.1.val,p.2.val)
  inj' := by
    intro p q he
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst he)
    · exact Subtype.ext (congrArg Prod.snd he)

def liftArcs (S : Finset V) (F : Finset (S × S)) : Finset (V × V) :=
  F.map (arcEmbedding S)

theorem lift_arcs_card (S : Finset V) (F : Finset (S × S)) :
    (liftArcs S F).card = F.card := Finset.card_map _

theorem lift_arcs_mem (S : Finset V) (F : Finset (S × S)) (a b : S) :
    (a.val,b.val) ∈ liftArcs S F ↔ (a,b) ∈ F :=
  Finset.mem_map' (arcEmbedding S) (a := (a,b)) (s := F)

theorem local_retained_of_global (G : Digraph V) (S : Finset V)
    (F : Finset (V × V)) (E : Finset (S × S))
    (hsub : liftArcs S E ⊆ F) (a b : S)
    (he : (originalDeleteArcs G F).Adj a.val b.val) :
    (originalDeleteArcs (inducedDigraph G S) E).Adj a b := by
  exact ⟨he.1,fun hbad => he.2 (hsub ((lift_arcs_mem S E a b).2 hbad))⟩

/-- A closed retained path entirely within S would lift to an actual
    closed path in the locally repaired induced graph. -/
theorem outer_closed_impossible (G : Digraph V) (S : Finset V)
    (F : Finset (V × V)) (E : Finset (S × S))
    (hsub : liftArcs S E ⊆ F)
    (hacyc : OriginalAcyclic (originalDeleteArcs (inducedDigraph G S) E))
    (x : V) (hx : x ∈ S)
    (hp : Relation.TransGen (fun a b => a ∈ S ∧ b ∈ S ∧
      (originalDeleteArcs G F).Adj a b) x x) : False :=
  hacyc ⟨x,hx⟩
    (subtype_path_lift S (originalDeleteArcs G F).Adj
      (originalDeleteArcs (inducedDigraph G S) E).Adj
      (local_retained_of_global G S F E hsub) hp hx hx)

end FCSullivanGraph
