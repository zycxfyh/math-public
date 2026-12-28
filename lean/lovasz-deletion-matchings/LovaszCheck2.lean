import LovaszFiniteLogic
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_2 : check 2 = true := by decide +kernel
#print axioms check_2
end LovaszMin
