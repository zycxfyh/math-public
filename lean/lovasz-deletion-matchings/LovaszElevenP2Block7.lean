import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_8 : columnBlock table21 col2 8 1=true := by decide +kernel
theorem alt2_64 : altBlock true true table21 col2 alt2 64 8=true := by decide +kernel
theorem res2_32 : residualBlock true true table20 table21 res2 32 4=true := by decide +kernel
end LovaszMin.ElevenPackedData
