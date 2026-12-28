import LovaszBipartiteBasisReverse

namespace LovaszMin.BipartiteBasis
open Classical Relation
open BipartiteStructure
noncomputable section
universe u v

/-- Actual finite graphs with a fixed index set of distinguished vertices.
Repeated tests are permitted; the marked vertices are precisely their image.
All isomorphisms in the operations carry each mark pointwise. -/
structure MarkedGraph (I : Type v) where
  V : Type u
  finite : Fintype V
  G : SimpleGraph V
  roots : I→V

attribute [instance] MarkedGraph.finite

def mark {I : Type v} {V : Type u} [Fintype V] (G : SimpleGraph V) (roots : I→V) :
    MarkedGraph.{u,v} I := ⟨V,inferInstance,G,roots⟩

def Admissible {I : Type v} (A : MarkedGraph.{u,v} I) : Prop :=
  ∀ i, NativePerfect A.G {A.roots i}

def EdgeMinimal {I : Type v} (A : MarkedGraph.{u,v} I) : Prop :=
  ∀ a b, A.G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove A.G a b) {A.roots i}

inductive Step {I : Type v} (A B : MarkedGraph.{u,v} I) : Prop where
  | edge (a b : B.V) (h : B.G.Adj a b)
      (e : A.G ≃g nativeRemove B.G a b)
      (hr : ∀ i, e (A.roots i)=B.roots i) : Step A B
  | pair (e : addPair A.G ≃g B.G)
      (hr : ∀ i, e (.inl (A.roots i))=B.roots i) : Step A B
  | subdivision (a b : A.V) (h : A.G.Adj a b)
      (e : subdivide A.G a b ≃g B.G)
      (hr : ∀ i, e (.inl (A.roots i))=B.roots i) : Step A B

theorem Step.preserves {I : Type v} {A B : MarkedGraph.{u,v} I} (h : Step A B) :
    Admissible A → Admissible B := by
  intro ha i
  cases h with
  | edge a b he e hr =>
    have hp := (perfect_iso e (A.roots i)).mp (ha i)
    rw [hr i] at hp
    exact nativePerfect_mono (G := nativeRemove B.G a b) (H := B.G) (fun _ _ h=>h.1) hp
  | pair e hr =>
    rw [←hr i]
    exact (perfect_iso e _).mp ((addPair_perfect A.G (A.roots i)).mpr (ha i))
  | subdivision a b hab e hr =>
    rw [←hr i]
    exact (perfect_iso e _).mp (sub_perfect_forward hab (ha i))

abbrev OrderedEdges {V : Type*} (G : SimpleGraph V) := {p : V×V // G.Adj p.1 p.2}

def orderedEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    OrderedEdges G ≃ OrderedEdges H where
  toFun x := ⟨(e x.val.1,e x.val.2),e.map_adj_iff.mpr x.property⟩
  invFun y := ⟨(e.symm y.val.1,e.symm y.val.2),e.symm.map_adj_iff.mpr y.property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

def edgeMeasure {I : Type v} (A : MarkedGraph.{u,v} I) : Nat :=
  Fintype.card (OrderedEdges A.G)

def Grows {I : Type v} (A B : MarkedGraph.{u,v} I) : Prop :=
  Fintype.card A.V < Fintype.card B.V ∨
    (Fintype.card A.V=Fintype.card B.V ∧ edgeMeasure A<edgeMeasure B)

theorem remove_strict {V : Type*} [Fintype V] (G : SimpleGraph V) {a b : V} (he : G.Adj a b) :
    Fintype.card (OrderedEdges (nativeRemove G a b)) < Fintype.card (OrderedEdges G) := by
  let f : OrderedEdges (nativeRemove G a b)→OrderedEdges G := fun x=>⟨x.val,x.property.1⟩
  have hinj : Function.Injective f := fun x y h=>Subtype.ext (congrArg (fun w : OrderedEdges G=>w.val) h)
  have hn : (⟨(a,b),he⟩:OrderedEdges G)∉Set.range f := by
    rintro ⟨x,h⟩
    have hp : x.val=(a,b) := congrArg Subtype.val h
    exact x.property.2 (Or.inl ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩)
  exact Fintype.card_lt_of_injective_of_notMem f hinj hn

theorem Step.grows {I : Type v} {A B : MarkedGraph.{u,v} I} (h : Step A B) : Grows A B := by
  cases h with
  | edge a b he e hr =>
    refine Or.inr ⟨Fintype.card_congr e.toEquiv,?_⟩
    unfold edgeMeasure
    rw [Fintype.card_congr (orderedEquiv e)]
    exact remove_strict B.G he
  | pair e hr =>
    left
    have hh := Fintype.card_congr e.toEquiv
    simp at hh
    omega
  | subdivision a b he e hr =>
    left
    have hh := Fintype.card_congr e.toEquiv
    simp at hh
    omega

theorem chain_preserves {I : Type v} {A B : MarkedGraph.{u,v} I} (h : TransGen Step A B) :
    Admissible A → Admissible B := by
  intro ha
  induction h with
  | single h=>exact h.preserves ha
  | tail _ h ih=>exact h.preserves ih

theorem chain_grows {I : Type v} {A B : MarkedGraph.{u,v} I} (h : TransGen Step A B) :
    Grows A B := by
  induction h with
  | single h=>exact h.grows
  | tail _ h ih=>
    have hg := h.grows
    unfold Grows at *
    omega

/-- Original nonempty forward-generator relation, not just a local
degree condition. All steps strictly increase vertex or edge count. -/
def Basis {I : Type v} (B : MarkedGraph.{u,v} I) : Prop :=
  Admissible B ∧ ¬∃ A,Admissible A ∧ TransGen Step A B

theorem basis_iff_last {I : Type v} (B : MarkedGraph.{u,v} I) :
    Basis B ↔ Admissible B ∧ ¬∃ A,Admissible A ∧ Step A B := by
  unfold Basis
  have hh : (∃ A,Admissible A ∧ TransGen Step A B) ↔ ∃ A,Admissible A ∧ Step A B := by
    constructor
    · rintro ⟨A,ha,h⟩
      cases h with
      | single h=>exact ⟨A,ha,h⟩
      | tail pref last=>exact ⟨_,chain_preserves pref ha,last⟩
    · rintro ⟨A,ha,h⟩
      exact ⟨A,ha,TransGen.single h⟩
  rw [hh]

theorem basis_edgeMinimal {I : Type v} {B : MarkedGraph.{u,v} I} (h : Basis B) :
    EdgeMinimal B := by
  have hn := ((basis_iff_last B).mp h).2
  intro a b he
  by_contra hh
  have ha : ∀ i,NativePerfect (nativeRemove B.G a b) {B.roots i} := by
    intro i
    by_contra hi
    exact hh ⟨i,hi⟩
  let A := mark (nativeRemove B.G a b) B.roots
  let e : A.G ≃g nativeRemove B.G a b := ⟨Equiv.refl _,by intro x y; rfl⟩
  have hr : ∀ i, e (A.roots i)=B.roots i := by
    intro i
    change (Equiv.refl B.V) (B.roots i)=B.roots i; rfl
  exact hn ⟨A,ha,Step.edge a b he e hr⟩

#print axioms Step.preserves
#print axioms chain_grows
#print axioms basis_iff_last
#print axioms basis_edgeMinimal
end
end LovaszMin.BipartiteBasis
