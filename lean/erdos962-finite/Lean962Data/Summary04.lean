import Aggregate962
import Lean962Data.Group20
import Lean962Data.Group21
import Lean962Data.Group22
import Lean962Data.Group23
import Lean962Data.Group24
namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def heights20 : List (ℕ × ℕ) := []
theorem proj20 : chainHeights group20 = heights20 := by decide +kernel
theorem cover20 : chainOK 7561735 group20 7212780 = true := by decide +kernel
def heights21 : List (ℕ × ℕ) := []
theorem proj21 : chainHeights group21 = heights21 := by decide +kernel
theorem cover21 : chainOK 7908263 group21 7561736 = true := by decide +kernel
def heights22 : List (ℕ × ℕ) := [(8132064,191),(8132065,190)]
theorem proj22 : chainHeights group22 = heights22 := by decide +kernel
theorem cover22 : chainOK 8255573 group22 7908264 = true := by decide +kernel
def heights23 : List (ℕ × ℕ) := [(8469630,192),(8469631,192),(8469632,192),(8469633,191),(8469634,190)]
theorem proj23 : chainHeights group23 = heights23 := by decide +kernel
theorem cover23 : chainOK 8600639 group23 8255574 = true := by decide +kernel
def heights24 : List (ℕ × ℕ) := [(8822592,196),(8822593,196),(8822594,196),(8822595,196),(8822596,196),(8822597,196),(8822598,196),(8822599,196),(8822600,196),(8822601,196),(8822602,196),(8822603,196),(8822604,195),(8822605,194),(8822606,193),(8822607,192),(8822608,191),(8822609,190)]
theorem proj24 : chainHeights group24 = heights24 := by decide +kernel
theorem cover24 : chainOK 8943087 group24 8600640 = true := by decide +kernel
end Erdos962Finite.Data
