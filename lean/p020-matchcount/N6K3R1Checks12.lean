import N6K3R1Data
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3R1chk96 : checkRange (2 : Key 3) (some 1) N6K3R1rows 1920 20 = true := by decide
theorem N6K3R1chk97 : checkRange (2 : Key 3) (some 1) N6K3R1rows 1940 20 = true := by decide
theorem N6K3R1chk98 : checkRange (2 : Key 3) (some 1) N6K3R1rows 1960 20 = true := by decide
end MatchingCount


