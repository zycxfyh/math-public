import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem tailRootG5Q11 : fastEmpty 5 7 11 33 40 = true := by decide +kernel
#print axioms tailRootG5Q11
end Zelinsky.NineDraft
