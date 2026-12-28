import LovaszSevenResidualData
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR24 : checkR data 24 = true := by decide +kernel
#print axioms checkR24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR34 : checkR data 34 = true := by decide +kernel
#print axioms checkR34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR36 : checkR data 36 = true := by decide +kernel
#print axioms checkR36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checkR40 : checkR data 40 = true := by decide +kernel
#print axioms checkR40

end LovaszMin.SevenResidual

