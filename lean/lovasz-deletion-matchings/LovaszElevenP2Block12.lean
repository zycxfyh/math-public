import LovaszElevenProfileData2
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem col2_13 : columnBlock table21 col2 13 1=true := by decide +kernel
end LovaszMin.ElevenPackedData
