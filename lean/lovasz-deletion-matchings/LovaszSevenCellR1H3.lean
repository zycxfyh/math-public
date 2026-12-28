import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkCellR1H3 : checkCell data 1 3 = true := by decide +kernel
#print axioms checkCellR1H3
end LovaszMin.SevenResidual
