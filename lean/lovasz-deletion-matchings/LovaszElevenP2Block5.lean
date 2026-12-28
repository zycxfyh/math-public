import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_6 : columnBlock table21 col2 6 1=true := by decide +kernel
theorem alt2_48 : altBlock true true table21 col2 alt2 48 8=true := by decide +kernel
theorem res2_24 : residualBlock true true table20 table21 res2 24 4=true := by decide +kernel
theorem elig2_2_4 : checkEligibility true table21 elig2 2 4=true := by decide +kernel
theorem elig2_2_5 : checkEligibility true table21 elig2 2 5=true := by decide +kernel
theorem elig2_2_6 : checkEligibility true table21 elig2 2 6=true := by decide +kernel
end LovaszMin.ElevenPackedData
