import LovaszFiniteLogic
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem check_4 : check 4 = true := by decide +kernel
#print axioms check_4
end LovaszMin
