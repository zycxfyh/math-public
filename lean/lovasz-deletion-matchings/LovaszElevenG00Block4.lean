import LovaszElevenFastStats
import LovaszElevenPackedData00
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem close00_73 : checkCloseBlock table00 73 #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,75,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]=true := by decide +kernel
theorem upper00_73 : checkUpperBlock table00 73 #[#[134,146,191],
#[14,82],
#[82]]=true := by decide +kernel
theorem good00_1057 : fastGood table00 1057 161=true := by decide +kernel
end LovaszMin.ElevenPackedData
