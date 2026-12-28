import LovaszElevenFastStats
import LovaszElevenPackedData11
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem close11_0 : checkCloseBlock table11 0 #[#[4,6,8,2,3,1],
#[5,0,0,0,0,0],
#[0,0,9,0,0,0],
#[0,7,0,0,0,0],
#[0,0,0,0,0,5],
#[0,0,0,0,0,0],
#[0,0,0,0,7,0],
#[0,0,0,0,0,0],
#[0,0,0,9,0,0],
#[0,0,0,0,0,0]]=true := by decide +kernel
theorem upper11_0 : checkUpperBlock table11 0 #[#[36,22,6,12,0,23,1,14,3,9],
#[22,28,32,23,23,24,34,26,30],
#[6,18,7,29,8,19,9,9],
#[12,13,33,14,14,16,20],
#[0,23,2,15,4,10],
#[23,25,35,27,31],
#[1,14,5,11],
#[14,17,21],
#[3,9],
#[9]]=true := by decide +kernel
theorem good11_0 : fastGood table11 0 36=true := by decide +kernel
theorem bad11_0 : fastBad table11 0 1=true := by decide +kernel
end LovaszMin.ElevenPackedData
