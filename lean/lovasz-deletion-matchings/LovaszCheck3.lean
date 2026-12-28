import LovaszFiniteLogic
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_3 : check 3 = true := by decide +kernel
#print axioms check_3
end LovaszMin
