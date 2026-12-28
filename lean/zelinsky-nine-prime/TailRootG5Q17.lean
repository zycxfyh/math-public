import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem tailRootG5Q17 : fastEmpty 5 7 17 51 64 = true := by decide +kernel
#print axioms tailRootG5Q17
end Zelinsky.NineDraft
