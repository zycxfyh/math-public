import LovaszDenseFastCheck
namespace LovaszMin.DenseColour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1_010C2_000_ok : checkRows (rootSlice (![0,1,0] : PatternIndex) (some 1) 0 24) []=true := by
  apply fastRows_sound
  decide +kernel
end LovaszMin.DenseColour
