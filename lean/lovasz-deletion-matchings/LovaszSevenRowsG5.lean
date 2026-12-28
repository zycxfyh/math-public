import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR18 : checkR data 18 = true := by decide +kernel
#print axioms checkR18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR5 : checkR data 5 = true := by decide +kernel
#print axioms checkR5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR21 : checkR data 21 = true := by decide +kernel
#print axioms checkR21

end LovaszMin.SevenResidual

