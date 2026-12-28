import UlamSemantics
namespace UlamFive
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem adjRow1 : ∀ b : Vertex, adjacent 1 b = true ↔ (1 : Vertex) ≠ b ∧ shareTriple 1 b := by unfold shareTriple; decide
theorem adjRow2 : ∀ b : Vertex, adjacent 2 b = true ↔ (2 : Vertex) ≠ b ∧ shareTriple 2 b := by unfold shareTriple; decide
theorem adjRow3 : ∀ b : Vertex, adjacent 3 b = true ↔ (3 : Vertex) ≠ b ∧ shareTriple 3 b := by unfold shareTriple; decide
theorem adjRow4 : ∀ b : Vertex, adjacent 4 b = true ↔ (4 : Vertex) ≠ b ∧ shareTriple 4 b := by unfold shareTriple; decide
theorem adjRow5 : ∀ b : Vertex, adjacent 5 b = true ↔ (5 : Vertex) ≠ b ∧ shareTriple 5 b := by unfold shareTriple; decide
theorem adjRow6 : ∀ b : Vertex, adjacent 6 b = true ↔ (6 : Vertex) ≠ b ∧ shareTriple 6 b := by unfold shareTriple; decide
theorem adjRow7 : ∀ b : Vertex, adjacent 7 b = true ↔ (7 : Vertex) ≠ b ∧ shareTriple 7 b := by unfold shareTriple; decide
theorem adjRow8 : ∀ b : Vertex, adjacent 8 b = true ↔ (8 : Vertex) ≠ b ∧ shareTriple 8 b := by unfold shareTriple; decide
theorem adjRow9 : ∀ b : Vertex, adjacent 9 b = true ↔ (9 : Vertex) ≠ b ∧ shareTriple 9 b := by unfold shareTriple; decide
end UlamFive

