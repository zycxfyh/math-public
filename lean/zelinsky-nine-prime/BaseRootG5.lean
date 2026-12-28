import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem baseRootG5 : fastEmpty 5 7 7 35 48=true := by decide +kernel
#print axioms baseRootG5
end Zelinsky.NineDraft
