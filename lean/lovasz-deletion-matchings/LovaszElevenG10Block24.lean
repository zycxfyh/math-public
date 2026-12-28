import LovaszElevenFastStats
import LovaszElevenPackedData10
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem upper10_202 : checkUpperBlock table10 202 #[#[5518,6876,5761,5955],
#[6876,451,486],
#[5761,64],
#[5955]]=true := by decide +kernel
end LovaszMin.ElevenPackedData
