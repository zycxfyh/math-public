import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_3 : columnBlock table21 col2 3 1=true := by decide +kernel
theorem alt2_24 : altBlock true true table21 col2 alt2 24 8=true := by decide +kernel
theorem res2_12 : residualBlock true true table20 table21 res2 12 4=true := by decide +kernel
theorem elig2_1_2 : checkEligibility true table21 elig2 1 2=true := by decide +kernel
theorem elig2_1_3 : checkEligibility true table21 elig2 1 3=true := by decide +kernel
theorem elig2_1_4 : checkEligibility true table21 elig2 1 4=true := by decide +kernel
end LovaszMin.ElevenPackedData
