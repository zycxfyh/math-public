import LovaszElevenFastStats
import LovaszElevenPackedData21
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem close21_64 : checkCloseBlock table21 64 #[#[0,0,0,0,0,0,0,0,0,65,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]=true := by decide +kernel
theorem upper21_64 : checkUpperBlock table21 64 #[#[732,17],
#[17]]=true := by decide +kernel
end LovaszMin.ElevenPackedData
