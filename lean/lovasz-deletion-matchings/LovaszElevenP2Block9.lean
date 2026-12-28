import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_10 : columnBlock table21 col2 10 1=true := by decide +kernel
theorem alt2_80 : altBlock true true table21 col2 alt2 80 8=true := by decide +kernel
end LovaszMin.ElevenPackedData
