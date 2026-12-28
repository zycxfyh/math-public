import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR4 : checkR data 4 = true := by decide +kernel
#print axioms checkR4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR13 : checkR data 13 = true := by decide +kernel
#print axioms checkR13

end LovaszMin.SevenResidual

