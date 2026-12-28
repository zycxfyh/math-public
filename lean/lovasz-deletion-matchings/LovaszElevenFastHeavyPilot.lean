import LovaszElevenFastStats
import LovaszElevenPackedData10
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem good10_0 : fastGood table10 0 64=true := by decide +kernel
theorem bad10_0 : fastBad table10 0 64=true := by decide +kernel
end LovaszMin.ElevenPackedData
