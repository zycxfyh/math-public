import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_7 : columnBlock table21 col2 7 1=true := by decide +kernel
theorem alt2_56 : altBlock true true table21 col2 alt2 56 8=true := by decide +kernel
theorem res2_28 : residualBlock true true table20 table21 res2 28 4=true := by decide +kernel
end LovaszMin.ElevenPackedData
