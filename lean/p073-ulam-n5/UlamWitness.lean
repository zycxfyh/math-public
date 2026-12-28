import UlamResult
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def witness : Finset Vertex := {0,2,3,6,8,9,24,26,27,30,32,33,48,50,51,54,56,57}
theorem witness_card : witness.card = 18 := by decide
theorem witness_pair : ∀ a ∈ witness, ∀ b ∈ witness, a ≠ b → adjacent a b = true := by decide
theorem witness_not_cyl : ∀ x y z : Fin 5, ∃ a ∈ witness, ¬ (pos a x < pos a y ∧ pos a y < pos a z) := by decide

def Before4 (p : Equiv.Perm (Fin 5)) (x y z w : Fin 5) : Prop :=
  p x < p y ∧ p y < p z ∧ p z < p w
def UlamNear1 (p q : Equiv.Perm (Fin 5)) : Prop :=
  ∃ x y z w, Before4 p x y z w ∧ Before4 q x y z w

def ballMismatch : Array Vertex := #[26,3,8,8,2,0,26,0,2,2,0,0,3,0,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,2,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def badWitness (b : Vertex) : Vertex := ballMismatch[b.val]?.getD 0
theorem ballMismatch_mem : ∀ b : Vertex, badWitness b ∈ witness := by decide
theorem ballMismatch_correct : ∀ b : Vertex,
    ¬ ∃ x y z w : Fin 5,
      (pos (badWitness b) x < pos (badWitness b) y ∧ pos (badWitness b) y < pos (badWitness b) z ∧ pos (badWitness b) z < pos (badWitness b) w) ∧
      (pos b x < pos b y ∧ pos b y < pos b z ∧ pos b z < pos b w) := by decide

theorem witness_ball_indices : ∀ b : Vertex, ∃ a ∈ witness,
    ¬ ∃ x y z w : Fin 5,
      (pos a x < pos a y ∧ pos a y < pos a z ∧ pos a z < pos a w) ∧
      (pos b x < pos b y ∧ pos b y < pos b z ∧ pos b z < pos b w) :=
  fun b => ⟨badWitness b,ballMismatch_mem b,ballMismatch_correct b⟩

noncomputable def nativeWitness : Finset (Equiv.Perm (Fin 5)) := witness.map allPerms.toEmbedding

theorem original_five_witness :
    nativeWitness.card = 18 ∧
    (∀ p ∈ nativeWitness, ∀ q ∈ nativeWitness, p ≠ q → UlamNear2 p q) ∧
    (¬ ∃ x y z : Fin 5, ∀ p ∈ nativeWitness, Before3 p x y z) ∧
    (¬ ∃ center : Equiv.Perm (Fin 5), ∀ p ∈ nativeWitness, UlamNear1 p center) := by
  refine ⟨by simpa [nativeWitness] using witness_card,?_,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hab : a ≠ b := fun h => hpq (congrArg allPerms h)
    exact (near_indices a b).mpr ((adj_exact a b).mp (witness_pair a ha b hb hab)).2
  · rintro ⟨x,y,z,h⟩
    obtain ⟨a,ha,hn⟩ := witness_not_cyl x y z
    exact hn (h (allPerms a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
  · rintro ⟨center,h⟩
    obtain ⟨b,rfl⟩ := allPerms.surjective center
    obtain ⟨a,ha,hn⟩ := witness_ball_indices b
    exact hn (h (allPerms a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
end UlamFive


