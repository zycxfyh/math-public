import LovaszFiniteLogic
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_0 : check 0 = true := by decide +kernel
#print axioms check_0
end LovaszMin
