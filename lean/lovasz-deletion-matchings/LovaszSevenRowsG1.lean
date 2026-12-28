import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR8 : checkR data 8 = true := by decide +kernel
#print axioms checkR8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR14 : checkR data 14 = true := by decide +kernel
#print axioms checkR14

end LovaszMin.SevenResidual

