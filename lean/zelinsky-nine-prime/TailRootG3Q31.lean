import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem tailRootG3Q31 : fastEmpty 3 7 31 93 120 = true := by decide +kernel
#print axioms tailRootG3Q31
end Zelinsky.NineDraft
