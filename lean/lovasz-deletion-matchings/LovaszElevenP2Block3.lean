import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_4 : columnBlock table21 col2 4 1=true := by decide +kernel
theorem alt2_32 : altBlock true true table21 col2 alt2 32 8=true := by decide +kernel
theorem res2_16 : residualBlock true true table20 table21 res2 16 4=true := by decide +kernel
theorem elig2_1_5 : checkEligibility true table21 elig2 1 5=true := by decide +kernel
theorem elig2_1_6 : checkEligibility true table21 elig2 1 6=true := by decide +kernel
theorem elig2_2_0 : checkEligibility true table21 elig2 2 0=true := by decide +kernel
end LovaszMin.ElevenPackedData
