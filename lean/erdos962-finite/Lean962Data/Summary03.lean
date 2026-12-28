import Aggregate962
import Lean962Data.Group15
import Lean962Data.Group16
import Lean962Data.Group17
import Lean962Data.Group18
import Lean962Data.Group19
namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def heights15 : List (ℕ × ℕ) := []
theorem proj15 : chainHeights group15 = heights15 := by decide +kernel
theorem cover15 : chainOK 5810199 group15 5456815 = true := by decide +kernel
def heights16 : List (ℕ × ℕ) := []
theorem proj16 : chainHeights group16 = heights16 := by decide +kernel
theorem cover16 : chainOK 6162839 group16 5810200 = true := by decide +kernel
def heights17 : List (ℕ × ℕ) := []
theorem proj17 : chainHeights group17 = heights17 := by decide +kernel
theorem cover17 : chainOK 6513479 group17 6162840 = true := by decide +kernel
def heights18 : List (ℕ × ℕ) := []
theorem proj18 : chainHeights group18 = heights18 := by decide +kernel
theorem cover18 : chainOK 6862444 group18 6513480 = true := by decide +kernel
def heights19 : List (ℕ × ℕ) := []
theorem proj19 : chainHeights group19 = heights19 := by decide +kernel
theorem cover19 : chainOK 7212779 group19 6862445 = true := by decide +kernel
end Erdos962Finite.Data
