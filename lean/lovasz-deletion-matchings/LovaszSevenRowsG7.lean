import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR9 : checkR data 9 = true := by decide +kernel
#print axioms checkR9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR10 : checkR data 10 = true := by decide +kernel
#print axioms checkR10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR17 : checkR data 17 = true := by decide +kernel
#print axioms checkR17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR20 : checkR data 20 = true := by decide +kernel
#print axioms checkR20

end LovaszMin.SevenResidual

