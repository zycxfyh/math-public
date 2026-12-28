import N6K3UData
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3Uchk0 : checkRange (2 : Key 3) none N6K3Urows 0 20 = true := by decide
theorem N6K3Uchk1 : checkRange (2 : Key 3) none N6K3Urows 20 20 = true := by decide
theorem N6K3Uchk2 : checkRange (2 : Key 3) none N6K3Urows 40 20 = true := by decide
theorem N6K3Uchk3 : checkRange (2 : Key 3) none N6K3Urows 60 20 = true := by decide
theorem N6K3Uchk4 : checkRange (2 : Key 3) none N6K3Urows 80 20 = true := by decide
theorem N6K3Uchk5 : checkRange (2 : Key 3) none N6K3Urows 100 20 = true := by decide
theorem N6K3Uchk6 : checkRange (2 : Key 3) none N6K3Urows 120 20 = true := by decide
theorem N6K3Uchk7 : checkRange (2 : Key 3) none N6K3Urows 140 20 = true := by decide
end MatchingCount


