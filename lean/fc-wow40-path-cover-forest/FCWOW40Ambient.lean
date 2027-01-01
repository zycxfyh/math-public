/- Literal definition bridge for WOWII40, exact immutable sources.
   Copyright 2026 The Formal Conjectures Authors (Induced.lean and
   PathCover.lean definition expressions), Apache-2.0.
   Mathlib bipartite/coloring definitions, Mitchell Horner, Arthur Paulino,
   Kyle Miller, Apache-2.0. AcyclicLiteral is already accepted. Only these
   definition expressions are needed, not the unavailable old proof modules. -/
import FCWOW40BridgeGain
import Mathlib.Order.Lattice.Nat

namespace FCWOW40Ambient
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40BridgeGain FCWOW40LocalShore
open scoped BigOperators

/-- Exact expansion of old Mathlib IsBipartite ≡ Colorable 2 ≡
    Nonempty (Coloring (Fin 2)) ≡ Nonempty (graph hom to completeGraph). -/
def BipartiteLiteral {V : Type*} (H : SimpleGraph V) : Prop :=
  Nonempty (H →g completeGraph (Fin 2))

theorem bipartite_literal_iff {V : Type*} (H : SimpleGraph V) :
    BipartiteLiteral H ↔ ∃ c : V → Fin 2, ∀ u v, H.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c,fun u v h => c.map_adj h⟩
  · rintro ⟨c,hc⟩
    exact ⟨⟨c,fun {u v} h => hc u v h⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact FC Induced.lean expressions with the local literal predicates. -/
noncomputable def forestSize (G : SimpleGraph V) : Nat :=
  sSup { n | ∃ S : Finset V, AcyclicLiteral (G.induce (S : Set V)) ∧ S.card = n }

noncomputable def bipSize (G : SimpleGraph V) : Nat :=
  sSup { n | ∃ S : Finset V, BipartiteLiteral (G.induce (S : Set V)) ∧ S.card = n }

/-- Exact FC PathCover.lean expressions, with the original actual Walk. -/
def IsPathCoverLiteral (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

noncomputable def pathCoverNumber (G : SimpleGraph V) : Nat :=
  sInf { k | ∃ P : Finset (Finset V), P.card = k ∧ IsPathCoverLiteral G P }

def MaxBipWitness (G : SimpleGraph V) (S : Finset V) : Prop :=
  BipartiteLiteral (G.induce (S : Set V)) ∧ S.card = bipSize G

theorem forest_card_lower (G : SimpleGraph V) {S : Finset V}
    (h : AcyclicLiteral (G.induce (S : Set V))) : S.card ≤ forestSize G := by
  unfold forestSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun _ ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩
  · exact ⟨S,h,rfl⟩

theorem bip_card_lower (G : SimpleGraph V) {S : Finset V}
    (h : BipartiteLiteral (G.induce (S : Set V))) : S.card ≤ bipSize G := by
  unfold bipSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun _ ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩
  · exact ⟨S,h,rfl⟩

theorem maximum_bip_witness_exists (G : SimpleGraph V) : ∃ S, MaxBipWitness G S := by
  classical
  let C : Set Nat := {n | ∃ T : Finset V,
    BipartiteLiteral (G.induce (T : Set V)) ∧ T.card=n}
  have hne : C.Nonempty := by
    refine ⟨0,∅,?_,by simp⟩
    apply (bipartite_literal_iff _).mpr
    refine ⟨fun _ => 0,?_⟩
    intro u v _
    exact (Finset.notMem_empty u.val u.property).elim
  have hbd : BddAbove C := ⟨Fintype.card V,fun _ ⟨T,_,he⟩ => he ▸ T.card_le_univ⟩
  obtain ⟨S,hs,he⟩ := Nat.sSup_mem hne hbd
  exact ⟨S,hs,he⟩

theorem bip_size_le_univ (G : SimpleGraph V) : bipSize G ≤ Fintype.card V := by
  obtain ⟨S,_,hs⟩ := maximum_bip_witness_exists G
  exact hs ▸ S.card_le_univ

/-- A forest selected in the induced subtype S transports to the original
    graph by the injective vertex projection. Edges are the actual ambient
    adjacencies restricted to that image, so induced forest semantics survive. -/
theorem induced_forest_lift (G : SimpleGraph V) (S : Finset V)
    (R : Finset ↥(S : Set V))
    (h : AcyclicLiteral ((G.induce (S : Set V)).induce (R : Set ↥(S : Set V)))) :
    ∃ W : Finset V, W ⊆ S ∧ AcyclicLiteral (G.induce (W : Set V)) ∧ W.card=R.card := by
  classical
  let W := R.image (fun z : ↥(S : Set V) => z.val)
  have hWS : W ⊆ S := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.property
  have hex : ∀ z : ↥(W : Set V), ∃ w ∈ R, (w : ↥(S : Set V)).val = z.val :=
    fun z => mem_image.mp z.property
  let inv : ↥(W : Set V) → ↥(R : Set ↥(S : Set V)) :=
    fun z => ⟨Classical.choose (hex z),(Classical.choose_spec (hex z)).1⟩
  have hval : ∀ z, (inv z).val.val = z.val :=
    fun z => (Classical.choose_spec (hex z)).2
  let f : G.induce (W : Set V) →g (G.induce (S : Set V)).induce (R : Set ↥(S : Set V)) :=
    ⟨inv, by
      intro a b hab
      change G.Adj (inv a).val.val (inv b).val.val
      rw [hval,hval]
      exact hab⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    change inv a = inv b at he
    calc
      a.val = (inv a).val.val := (hval a).symm
      _ = (inv b).val.val := congrArg (fun w : ↥(R : Set ↥(S : Set V)) => w.val.val) he
      _ = b.val := hval b
  refine ⟨W,hWS,?_,?_⟩
  · intro v q hq
    exact h (q.map f) (hq.map hf)
  · exact Finset.card_image_of_injective R Subtype.val_injective

theorem induced_forest_card_lower (G : SimpleGraph V) (S : Finset V)
    (R : Finset ↥(S : Set V))
    (h : AcyclicLiteral ((G.induce (S : Set V)).induce (R : Set ↥(S : Set V)))) :
    R.card ≤ forestSize G := by
  obtain ⟨W,_,hf,hc⟩ := induced_forest_lift G S R h
  simpa only [hc] using forest_card_lower G hf

end FCWOW40Ambient
