import N6K2R1Data
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2R1chk0 : checkRange (1 : Key 3) (some 1) N6K2R1rows 0 20 = true := by decide
end MatchingCount


