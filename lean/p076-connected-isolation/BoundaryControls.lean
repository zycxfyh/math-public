import NativeAnswer
namespace BlockIsolation
open Finset SimpleGraph

theorem walk_preserves {α : Type*} {G : SimpleGraph α} (P : α→Prop)
    (h : ∀ a b, G.Adj a b → P a → P b) {a b : α} (hr : G.Reachable a b)
    (ha : P a) : P b := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (h _ _ hadj ha)

variable {q t s k : ℕ}
theorem U_to_C_isS {a b : V q t s k} (ha : ¬isC a) (hb : isC b)
    (he : (graph q t s k).Adj a b) : isS a := by
  rcases he.2 with ⟨hc,_⟩|⟨_,hc|hc|hc⟩
  · exact (ha hc).elim
  · exact (hc.2 hb).elim
  · exact (ha hc.1).elim
  · exact hc.1

def supports (x : Fin q) : Finset (V q t s k) := Finset.univ.image (S x)

theorem supports_card (x : Fin q) : (supports (t:=t) (s:=s) (k:=k) x).card = s := by
  rw [supports,Finset.card_image_of_injective]
  · simp
  · intro a b he; simpa [S] using he

theorem support_mem_of_isS {u : V q t s k} (h : isS u) : u∈supports u.1 := by
  rcases u with ⟨x,a⟩
  rcases a with a|b
  · exact False.elim h
  · rcases b with i|j
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · exact False.elim h

theorem supports_disconnect (x : Fin q) (ht : 0<t) (hk : 0<k) :
    ¬ ((graph q t s k).induce {v | v∉supports x}).Preconnected := by
  let X := supports (t:=t) (s:=s) (k:=k) x
  let a : {v : V q t s k // v∉X} := ⟨Q x ⟨0,hk⟩,by simp [X,supports,Q,S]⟩
  let b : {v : V q t s k // v∉X} := ⟨C x ⟨0,ht⟩,by simp [X,supports,C,S]⟩
  let P (u : {v : V q t s k // v∉X}) := u.val.1=x ∧ ¬isC u.val
  intro h
  have hp : ∀ u v : {v : V q t s k // v∉X},
      ((graph q t s k).induce {v | v∉X}).Adj u v → P u → P v := by
    intro u v he hu
    change (graph q t s k).Adj u.val v.val at he
    refine ⟨(local_of_U hu.2 he).symm.trans hu.1,?_⟩
    intro hv
    have hh := support_mem_of_isS (U_to_C_isS hu.2 hv he)
    rw [hu.1] at hh
    exact u.property hh
  have hh := walk_preserves P hp (h a b) ⟨rfl,not_isC_Q _ _⟩
  exact hh.2 (isC_C _ _)

theorem vertex_not_next (hq : 0<q) (ht : 0<t) (hk : 0<k) :
    ¬VertexConnectedAtLeast (graph q t s k) (s+1) := by
  intro h
  let x : Fin q := ⟨0,hq⟩
  exact supports_disconnect x ht hk (h (supports x) (by rw [supports_card]; omega))

def bridgeSet (x : Fin q) : Finset (Sym2 (V q t s k)) :=
  Finset.univ.image (fun p : Fin t×Fin s => s(C x p.1,S x p.2))

theorem bridgeSet_card (x : Fin q) : (bridgeSet (k:=k) (t:=t) (s:=s) x).card=t*s := by
  rw [bridgeSet,Finset.card_image_of_injective]
  · simp
  · intro a b he
    rcases Sym2.eq_iff.mp he with he|he
    · apply Prod.ext
      · simpa [C] using congrArg Prod.snd he.1
      · simpa [S] using congrArg Prod.snd he.2
    · simp [C,S] at he

theorem bridge_disconnect (x : Fin q) (ht : 0<t) (hk : 0<k) :
    ¬ ((graph q t s k).deleteEdges ((bridgeSet x : Finset (Sym2 (V q t s k))) : Set (Sym2 (V q t s k)))).Preconnected := by
  let E := ((bridgeSet (k:=k) (t:=t) (s:=s) x : Finset (Sym2 (V q t s k))) : Set (Sym2 (V q t s k)))
  let P (u : V q t s k) := u.1=x ∧ ¬isC u
  intro h
  have hp : ∀ a b, ((graph q t s k).deleteEdges E).Adj a b → P a → P b := by
    intro a b he ha
    have he' := deleteEdges_adj.mp he
    refine ⟨(local_of_U ha.2 he'.1).symm.trans ha.1,?_⟩
    intro hb
    have hs := U_to_C_isS ha.2 hb he'.1
    have hbx : b.1=x := (local_of_U ha.2 he'.1).symm.trans ha.1
    obtain ⟨xa,ra⟩ := a
    obtain ⟨xb,rb⟩ := b
    have hxa := ha.1
    change xa=x at hxa
    change xb=x at hbx
    subst xa
    subst xb
    rcases ra with ra|ra
    · exact False.elim hs
    · rcases ra with j|ra
      · rcases rb with i|rb
        · apply he'.2
          change s(S x j,C x i)∈E
          rw [Sym2.eq_swap]
          exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
        · exact False.elim hb
      · exact False.elim hs
  have hh := walk_preserves P hp (h (Q x ⟨0,hk⟩) (C x ⟨0,ht⟩)) ⟨rfl,not_isC_Q _ _⟩
  exact hh.2 (isC_C _ _)

theorem edge_not_next (hq : 0<q) (ht : 0<t) (hk : 0<k) :
    ¬(graph q t s k).IsEdgeConnected ((t*s+1 : ℕ) : ℕ∞) := by
  intro h
  let x : Fin q := ⟨0,hq⟩
  have he : ((bridgeSet (t:=t) (s:=s) (k:=k) x : Finset (Sym2 (V q t s k))) : Set (Sym2 (V q t s k))).encard < ((t*s+1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard,bridgeSet_card]
    exact_mod_cast Nat.lt_succ_self _
  exact bridge_disconnect x ht hk (SimpleGraph.isEdgeConnected_iff.mp h he)

#print axioms vertex_not_next
#print axioms edge_not_next
end BlockIsolation



