import LovaszElevenFastStats
import LovaszElevenPackedData01
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem close01_16 : checkCloseBlock table01 16 #[#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,20,0,21,0,19,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,24,25,0,23,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0]]=true := by decide +kernel
theorem upper01_16 : checkUpperBlock table01 16 #[#[16,48,19,113,27,50,22,76,29,22],
#[32,36,126,43,36,38,84,45,52],
#[213,95,8,34,5,62,14,23],
#[95,103,124,100,136,107,116],
#[8,42,14,69,14,30],
#[34,39,85,46,53],
#[214,59,11,20],
#[59,67,74],
#[11,28],
#[20]]=true := by decide +kernel
end LovaszMin.ElevenPackedData
