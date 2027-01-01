import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FCWOW40BridgeFiber
open SimpleGraph
variable {V ι : Type*} {G : SimpleGraph V}

/-- Literal Mathlib56a IsAcyclic predicate (Acyclic.lean, Kyle Miller,
Apache-2.0), retained without the unavailable Acyclic module. -/
def AcyclicLiteral (H : SimpleGraph V) : Prop := ∀ ⦃v : V⦄ (c : H.Walk v v), ¬c.IsCycle

/-- A condition on the actual traversed edges suffices for one walk's
labels to stay constant. No connected-components implementation is needed. -/
theorem support_label_eq (label : V → ι) {u v : V} (p : G.Walk u v) :
    (∀ a b, s(a,b) ∈ p.edges → label a = label b) →
    ∀ z ∈ p.support, label z = label u := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    intro h z hz
    have hab' : label a = label b := h a b (by simp)
    have hz' : z = a ∨ z ∈ q.support := by
      simpa only [Walk.support_cons, List.mem_cons] using hz
    rcases hz' with rfl | hz'
    · rfl
    · exact (ih (fun x y he => h x y (by simp [he])) z hz').trans hab'.symm

/-- Cross-label edges may exist, but every such edge must be an actual bridge
in the original graph G. For any selected vertex set S, induced acyclicity
then decomposes exactly over its label fibres. -/
theorem induced_acyclic_iff_bridge_fibers
    (label : V → ι) (S : Set V)
    (hcross : ∀ a b, s(a,b) ∈ G.edgeSet →
      label a ≠ label b → G.IsBridge s(a,b)) :
    AcyclicLiteral (G.induce S) ↔
      ∀ i, AcyclicLiteral (G.induce {z | z ∈ S ∧ label z = i}) := by
  constructor
  · intro h i
    let f : G.induce {z | z ∈ S ∧ label z = i} →g G.induce S :=
      ⟨fun z => ⟨z.val,z.property.1⟩,fun he => he⟩
    have hf : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      exact congrArg (fun z : ↥S => z.val) he
    intro v p hp
    exact h (p.map f) (hp.map hf)
  · intro h v q hq
    let e : G.induce S ↪g G := SimpleGraph.Embedding.induce _
    let p := q.map e.toHom
    have hp : p.IsCycle := hq.map e.injective
    have heq : ∀ a b, s(a,b) ∈ p.edges → label a = label b := by
      intro a b he
      by_contra hn
      exact (hcross a b (p.edges_subset_edgeSet he) hn).notMem_edges_of_isCycle hp he
    let i := label (e v)
    let R : Set V := {z | z ∈ S ∧ label z = i}
    have hR : ∀ z ∈ p.support, z ∈ R := by
      intro z hz
      have hS : z ∈ S := by
        have hz' := hz
        change z ∈ (q.map e.toHom).support at hz'
        rw [Walk.support_map] at hz'
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz'
        exact w.property
      exact ⟨hS,support_label_eq label p heq z hz⟩
    let r := p.induce R hR
    have hrmap : (r.map (SimpleGraph.Embedding.induce R).toHom).IsCycle := by
      simpa [r] using hp
    have hr : r.IsCycle := Walk.IsCycle.of_map hrmap
    exact h i r hr

end FCWOW40BridgeFiber
