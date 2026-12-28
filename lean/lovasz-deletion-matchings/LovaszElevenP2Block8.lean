import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_9 : columnBlock table21 col2 9 1=true := by decide +kernel
theorem alt2_72 : altBlock true true table21 col2 alt2 72 8=true := by decide +kernel
theorem res2_36 : residualBlock true true table20 table21 res2 36 1=true := by decide +kernel
end LovaszMin.ElevenPackedData
