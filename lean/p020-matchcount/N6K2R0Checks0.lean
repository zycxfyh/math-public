import N6K2R0Data
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2R0chk0 : checkRange (1 : Key 3) (some 0) N6K2R0rows 0 20 = true := by decide
theorem N6K2R0chk1 : checkRange (1 : Key 3) (some 0) N6K2R0rows 20 20 = true := by decide
theorem N6K2R0chk2 : checkRange (1 : Key 3) (some 0) N6K2R0rows 40 20 = true := by decide
theorem N6K2R0chk3 : checkRange (1 : Key 3) (some 0) N6K2R0rows 60 20 = true := by decide
theorem N6K2R0chk4 : checkRange (1 : Key 3) (some 0) N6K2R0rows 80 20 = true := by decide
theorem N6K2R0chk5 : checkRange (1 : Key 3) (some 0) N6K2R0rows 100 20 = true := by decide
theorem N6K2R0chk6 : checkRange (1 : Key 3) (some 0) N6K2R0rows 120 20 = true := by decide
theorem N6K2R0chk7 : checkRange (1 : Key 3) (some 0) N6K2R0rows 140 20 = true := by decide
end MatchingCount


