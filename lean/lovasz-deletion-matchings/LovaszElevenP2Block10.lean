import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_11 : columnBlock table21 col2 11 1=true := by decide +kernel
theorem alt2_88 : altBlock true true table21 col2 alt2 88 2=true := by decide +kernel
end LovaszMin.ElevenPackedData
