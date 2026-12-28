import N6K3R1Data
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3R1chk0 : checkRange (2 : Key 3) (some 1) N6K3R1rows 0 20 = true := by decide
theorem N6K3R1chk1 : checkRange (2 : Key 3) (some 1) N6K3R1rows 20 20 = true := by decide
theorem N6K3R1chk2 : checkRange (2 : Key 3) (some 1) N6K3R1rows 40 20 = true := by decide
theorem N6K3R1chk3 : checkRange (2 : Key 3) (some 1) N6K3R1rows 60 20 = true := by decide
theorem N6K3R1chk4 : checkRange (2 : Key 3) (some 1) N6K3R1rows 80 20 = true := by decide
theorem N6K3R1chk5 : checkRange (2 : Key 3) (some 1) N6K3R1rows 100 20 = true := by decide
theorem N6K3R1chk6 : checkRange (2 : Key 3) (some 1) N6K3R1rows 120 20 = true := by decide
theorem N6K3R1chk7 : checkRange (2 : Key 3) (some 1) N6K3R1rows 140 20 = true := by decide
end MatchingCount


