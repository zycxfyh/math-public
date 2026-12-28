import LovaszElevenFastStats
import LovaszElevenPackedData10
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem upper10_194 : checkUpperBlock table10 194 #[#[5428,8871,5902,6157,5498,7446,5744,102,5551,6896,5781,31],
#[8871,2355,2431,8915,2950,2289,2445,2224,2771,2300,2369],
#[5902,174,5938,922,6068,181,31,494,69,31],
#[6157,102,1018,145,102,6228,546,6331,188],
#[5465,7426,5724,6185,5567,6904,6,5983],
#[7426,868,1010,837,1266,878,933],
#[5724,140,6,459,6,72],
#[6185,109,549,150,191]]=true := by decide +kernel
end LovaszMin.ElevenPackedData
