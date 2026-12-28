import Aggregate962
import Lean962Data.Group05
import Lean962Data.Group06
import Lean962Data.Group07
import Lean962Data.Group08
import Lean962Data.Group09
namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def heights05 : List (ℕ × ℕ) := []
theorem proj05 : chainHeights group05 = heights05 := by decide +kernel
theorem cover05 : chainOK 2230100 group05 1864662 = true := by decide +kernel
def heights06 : List (ℕ × ℕ) := []
theorem proj06 : chainHeights group06 = heights06 := by decide +kernel
theorem cover06 : chainOK 2593727 group06 2230101 = true := by decide +kernel
def heights07 : List (ℕ × ℕ) := []
theorem proj07 : chainHeights group07 = heights07 := by decide +kernel
theorem cover07 : chainOK 2955752 group07 2593728 = true := by decide +kernel
def heights08 : List (ℕ × ℕ) := []
theorem proj08 : chainHeights group08 = heights08 := by decide +kernel
theorem cover08 : chainOK 3316767 group08 2955753 = true := by decide +kernel
def heights09 : List (ℕ × ℕ) := []
theorem proj09 : chainHeights group09 = heights09 := by decide +kernel
theorem cover09 : chainOK 3676079 group09 3316768 = true := by decide +kernel
end Erdos962Finite.Data
