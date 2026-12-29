import LovaszDenseFastCheck
namespace LovaszMin.DenseColour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1_101C4_000_ok : checkRows (rootSlice (![1,0,1] : PatternIndex) (some 3) 0 24) []=true := by
  apply fastRows_sound
  decide +kernel
end LovaszMin.DenseColour
