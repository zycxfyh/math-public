import UlamData
namespace UlamFive
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def shareTriple (a b : Vertex) : Prop :=
  ∃ x y z : Fin 5, pos a x < pos a y ∧ pos a y < pos a z ∧
    pos b x < pos b y ∧ pos b y < pos b z

theorem adj_row_example : ∀ b : Vertex, adjacent 0 b = true ↔
    0 ≠ b ∧ shareTriple 0 b := by
  unfold shareTriple
  decide

theorem perm_inj : Function.Injective perm := by
  have h : ∀ i j : Vertex, (∀ x : Fin 5, pos i x = pos j x) → i = j := by decide
  intro i j hij
  apply h i j
  intro x
  exact congrArg (fun p : Equiv.Perm (Fin 5) => p x) hij

theorem perm_surj : Function.Surjective perm := by
  have hcard : Fintype.card Vertex = Fintype.card (Equiv.Perm (Fin 5)) := by
    rw [Fintype.card_perm]
    decide
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp perm_inj

noncomputable def allPerms : Vertex ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective perm ⟨perm_inj,perm_surj⟩
end UlamFive

