import OPL181Leaf

namespace OPL181

/-- The 26 listed undirected weighted edges, in the same order as the hosted
    certificate. The explicit witness theorem binds them to the accepted table. -/
def certificateEdges : List BudgetEdge :=
  [⟨0,1,4⟩,⟨0,8,11⟩,⟨0,14,1⟩,⟨1,9,10⟩,⟨1,13,1⟩,⟨2,3,3⟩,⟨2,10,10⟩,
   ⟨2,14,1⟩,⟨3,12,10⟩,⟨3,16,1⟩,⟨4,7,1⟩,⟨4,10,1⟩,⟨4,13,6⟩,⟨5,7,12⟩,
   ⟨5,8,1⟩,⟨5,15,1⟩,⟨6,7,1⟩,⟨6,11,1⟩,⟨6,15,10⟩,⟨8,9,1⟩,⟨10,12,3⟩,
   ⟨11,12,1⟩,⟨13,17,6⟩,⟨14,17,18⟩,⟨15,17,2⟩,⟨16,17,7⟩]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
theorem certificate_edge_witness (a b : Vertex) (hb : b ∈ neighbors a) :
    ∃ e ∈ certificateEdges,
      ((e.left=a ∧ e.right=b) ∨ (e.left=b ∧ e.right=a)) ∧
        e.cost = edgeWeight a b := by
  have h : ∀ x ∈ List.finRange 18, ∀ z ∈ neighbors x,
      ∃ e ∈ certificateEdges,
        ((e.left=x ∧ e.right=z) ∨ (e.left=z ∧ e.right=x)) ∧
          e.cost = edgeWeight x z := by decide
  exact h a (List.mem_finRange a) b hb

def maskVertices (m : Nat) : List Vertex :=
  (List.finRange 18).filter (fun v => decide (m / 2^v.val % 2 = 1))

theorem mem_maskVertices (m : Nat) (v : Vertex) :
    v ∈ maskVertices m ↔ m / 2^v.val % 2 = 1 := by
  simp [maskVertices]

def leafCap (x y : Vertex) (prev : Option Vertex) (R : List Vertex) (B : Nat) : Prop :=
  (∀ v ∈ R, v ∈ terminals → v ≠ x → arm v ≤ B) ∧
    (∀ v ∈ R, ∀ z ∈ neighbors v, (v ≠ y ∨ some z ≠ prev) →
      edgeWeight v z - 1 ≤ B)

instance (x y : Vertex) (prev : Option Vertex) (R : List Vertex) (B : Nat) :
    Decidable (leafCap x y prev R B) := by
  unfold leafCap
  letI dterm : DecidablePred (fun v : Vertex => v ∈ terminals → v ≠ x → arm v ≤ B) :=
    fun v => by infer_instance
  letI dpart : DecidablePred (fun v : Vertex => ∀ z ∈ neighbors v,
      (v ≠ y ∨ some z ≠ prev) → edgeWeight v z - 1 ≤ B) := fun v => by
    letI : DecidablePred (fun z : Vertex =>
        (v ≠ y ∨ some z ≠ prev) → edgeWeight v z - 1 ≤ B) :=
      fun z => by infer_instance
    exact List.decidableBAll _ _
  letI : Decidable (∀ v ∈ R, v ∈ terminals → v ≠ x → arm v ≤ B) :=
    List.decidableBAll _ R
  letI : Decidable (∀ v ∈ R, ∀ z ∈ neighbors v,
      (v ≠ y ∨ some z ≠ prev) → edgeWeight v z - 1 ≤ B) :=
    List.decidableBAll _ R
  infer_instance

end OPL181
