import LovaszFiniteLogic
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_1 : check 1 = true := by decide +kernel
#print axioms check_1
end LovaszMin
