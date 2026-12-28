import LovaszElevenFastStats
import LovaszElevenPackedData20
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem close20_16 : checkCloseBlock table20 16 #[#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,20,0,21,0,19,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,24,25,0,23,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0],
#[0,0,0,0,0,0,0,0,0,0]]=true := by decide +kernel
theorem upper20_16 : checkUpperBlock table20 16 #[#[169,29,172,76,176,31,9,44,12,9],
#[15,19,87,25,19,21,51,27,33],
#[157,60,164,17,2,38,6,10],
#[60,67,85,65,95,71,79],
#[164,24,6,41,6,13],
#[17,22,52,28,34],
#[160,35,3,7],
#[35,39,42],
#[3,11],
#[7]]=true := by decide +kernel
end LovaszMin.ElevenPackedData
