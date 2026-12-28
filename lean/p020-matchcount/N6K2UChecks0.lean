import N6K2UData
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2Uchk0 : checkRange (1 : Key 3) none N6K2Urows 0 20 = true := by decide
theorem N6K2Uchk1 : checkRange (1 : Key 3) none N6K2Urows 20 20 = true := by decide
theorem N6K2Uchk2 : checkRange (1 : Key 3) none N6K2Urows 40 20 = true := by decide
theorem N6K2Uchk3 : checkRange (1 : Key 3) none N6K2Urows 60 20 = true := by decide
theorem N6K2Uchk4 : checkRange (1 : Key 3) none N6K2Urows 80 20 = true := by decide
theorem N6K2Uchk5 : checkRange (1 : Key 3) none N6K2Urows 100 20 = true := by decide
theorem N6K2Uchk6 : checkRange (1 : Key 3) none N6K2Urows 120 20 = true := by decide
theorem N6K2Uchk7 : checkRange (1 : Key 3) none N6K2Urows 140 20 = true := by decide
end MatchingCount


