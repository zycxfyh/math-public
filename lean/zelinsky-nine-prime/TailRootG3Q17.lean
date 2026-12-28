import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem tailRootG3Q17 : fastEmpty 3 7 17 51 64 = true := by decide +kernel
#print axioms tailRootG3Q17
end Zelinsky.NineDraft
