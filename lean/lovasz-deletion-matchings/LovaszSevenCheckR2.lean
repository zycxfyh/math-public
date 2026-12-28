import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR2 : checkR data 2 = true := by decide +kernel
#print axioms checkR2
end LovaszMin.SevenResidual
