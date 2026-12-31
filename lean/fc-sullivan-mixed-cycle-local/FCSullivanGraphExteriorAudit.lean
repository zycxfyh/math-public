import FCSullivanGraphExterior
namespace FCSullivanGraph
def cycle8WithIsolated : Digraph (Fin 9) :=
  ⟨fun i j => i.val < 8 ∧ j.val < 8 ∧ (i.val+1)%8 = j.val⟩
theorem isolated_control : ¬ (cycle8WithIsolated.Adj 8 0 ∨ cycle8WithIsolated.Adj 0 8) := by
  change ¬ ((8:Nat) < 8 ∧ (0:Nat) < 8 ∧ (8+1)%8 = 0 ∨
    (0:Nat) < 8 ∧ (8:Nat) < 8 ∧ (0+1)%8 = 8)
  decide +kernel
#print axioms saturated_outside_adjacent
#print axioms outside_has_neighbor
#print axioms other_missing_le_three
#print axioms shortest_forbids_triangle
#print axioms shortest_forbids_four
#print axioms actual_no_receiving_to_sending
#print axioms isolated_control
end FCSullivanGraph
