import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR32 : checkR data 32 = true := by decide +kernel
#print axioms checkR32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR22 : checkR data 22 = true := by decide +kernel
#print axioms checkR22

end LovaszMin.SevenResidual

