import Q810CounterexampleCavityTail
import Q810CounterexampleCoreCoefficients
namespace Q810.Counterexample
-- Actual correct counterparts of all three intentionally false controls.
theorem tail_threshold_positive : (2978196 : Nat) < 3 * 2 ^ 20 := by norm_num
theorem base_arc_exact : cavityA (show Arc from ⟨(16,0),by decide⟩) = (26 : Rat) := by
  have h : twiceA (show Arc from ⟨(16,0),by decide⟩) = 52 := by decide
  rw [cavityA,h]
  norm_num
theorem core_wrong_at_seven_positive :
    weightedCore pathCoreG pathCoreH 7 < weightedCore pathCoreG (pathCoreToggle 0 2) 7 := by
  rw [weightedCore_H,weightedCore_coeff]
  simp_rw [core_coeff_02]
  rw [row_weighted]
  norm_num
#print axioms tail_threshold_positive
#print axioms base_arc_exact
#print axioms core_wrong_at_seven_positive
end Q810.Counterexample
