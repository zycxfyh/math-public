import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR12 : checkR data 12 = true := by decide +kernel
#print axioms checkR12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR3 : checkR data 3 = true := by decide +kernel
#print axioms checkR3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR11 : checkR data 11 = true := by decide +kernel
#print axioms checkR11

end LovaszMin.SevenResidual

