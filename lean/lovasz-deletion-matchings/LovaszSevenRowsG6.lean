import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR33 : checkR data 33 = true := by decide +kernel
#print axioms checkR33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR6 : checkR data 6 = true := by decide +kernel
#print axioms checkR6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR38 : checkR data 38 = true := by decide +kernel
#print axioms checkR38

end LovaszMin.SevenResidual

