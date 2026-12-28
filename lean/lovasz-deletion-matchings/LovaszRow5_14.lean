import LovaszRows
namespace LovaszMin
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem checkRow_5_14 : checkRow 5 14 = true := by decide +kernel
#print axioms checkRow_5_14
end LovaszMin
