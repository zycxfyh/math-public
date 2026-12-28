import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem baseRootG1 : fastEmpty 1 7 7 35 48=true := by decide +kernel
#print axioms baseRootG1
end Zelinsky.NineDraft
