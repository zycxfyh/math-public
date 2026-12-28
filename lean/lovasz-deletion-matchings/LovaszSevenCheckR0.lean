import LovaszSevenCellR0H1
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR0 : checkR data 0 = true := by
  apply List.all_eq_true.mpr
  intro h _
  fin_cases h
  · decide +kernel
  · exact checkCellR0H1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms checkR0
end LovaszMin.SevenResidual

