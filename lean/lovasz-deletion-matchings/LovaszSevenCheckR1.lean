import LovaszSevenCellR1H3
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR1 : checkR data 1 = true := by
  apply List.all_eq_true.mpr
  intro h _
  fin_cases h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact checkCellR1H3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms checkR1
end LovaszMin.SevenResidual

