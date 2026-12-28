import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkCellR0H1 : checkCell data 0 1 = true := by rfl
#print axioms checkCellR0H1
end LovaszMin.SevenResidual
