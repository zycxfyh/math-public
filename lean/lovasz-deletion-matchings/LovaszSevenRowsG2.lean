import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR16 : checkR data 16 = true := by decide +kernel
#print axioms checkR16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR19 : checkR data 19 = true := by decide +kernel
#print axioms checkR19

end LovaszMin.SevenResidual

