import Aggregate962
import Lean962Data.Group00
import Lean962Data.Group01
import Lean962Data.Group02
import Lean962Data.Group03
import Lean962Data.Group04
namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def heights00 : List (ℕ × ℕ) := []
theorem proj00 : chainHeights group00 = heights00 := by decide +kernel
theorem cover00 : chainOK 380843 group00 0 = true := by decide +kernel
def heights01 : List (ℕ × ℕ) := []
theorem proj01 : chainHeights group01 = heights01 := by decide +kernel
theorem cover01 : chainOK 756295 group01 380844 = true := by decide +kernel
def heights02 : List (ℕ × ℕ) := []
theorem proj02 : chainHeights group02 = heights02 := by decide +kernel
theorem cover02 : chainOK 1127307 group02 756296 = true := by decide +kernel
def heights03 : List (ℕ × ℕ) := []
theorem proj03 : chainHeights group03 = heights03 := by decide +kernel
theorem cover03 : chainOK 1496704 group03 1127308 = true := by decide +kernel
def heights04 : List (ℕ × ℕ) := []
theorem proj04 : chainHeights group04 = heights04 := by decide +kernel
theorem cover04 : chainOK 1864661 group04 1496705 = true := by decide +kernel
end Erdos962Finite.Data
