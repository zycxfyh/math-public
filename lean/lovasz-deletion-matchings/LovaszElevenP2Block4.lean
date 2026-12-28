import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_5 : columnBlock table21 col2 5 1=true := by decide +kernel
theorem alt2_40 : altBlock true true table21 col2 alt2 40 8=true := by decide +kernel
theorem res2_20 : residualBlock true true table20 table21 res2 20 4=true := by decide +kernel
theorem elig2_2_1 : checkEligibility true table21 elig2 2 1=true := by decide +kernel
theorem elig2_2_2 : checkEligibility true table21 elig2 2 2=true := by decide +kernel
theorem elig2_2_3 : checkEligibility true table21 elig2 2 3=true := by decide +kernel
end LovaszMin.ElevenPackedData
