import Aggregate962
import Lean962Data.Group10
import Lean962Data.Group11
import Lean962Data.Group12
import Lean962Data.Group13
import Lean962Data.Group14
namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def heights10 : List (ℕ × ℕ) := []
theorem proj10 : chainHeights group10 = heights10 := by decide +kernel
theorem cover10 : chainOK 4034099 group10 3676080 = true := by decide +kernel
def heights11 : List (ℕ × ℕ) := []
theorem proj11 : chainHeights group11 = heights11 := by decide +kernel
theorem cover11 : chainOK 4391609 group11 4034100 = true := by decide +kernel
def heights12 : List (ℕ × ℕ) := []
theorem proj12 : chainHeights group12 = heights12 := by decide +kernel
theorem cover12 : chainOK 4746382 group12 4391610 = true := by decide +kernel
def heights13 : List (ℕ × ℕ) := []
theorem proj13 : chainHeights group13 = heights13 := by decide +kernel
theorem cover13 : chainOK 5102591 group13 4746383 = true := by decide +kernel
def heights14 : List (ℕ × ℕ) := []
theorem proj14 : chainHeights group14 = heights14 := by decide +kernel
theorem cover14 : chainOK 5456814 group14 5102592 = true := by decide +kernel
end Erdos962Finite.Data
