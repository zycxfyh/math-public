import LovaszDenseU1_101C0_000
import LovaszDenseU1_101C0_001
import LovaszDenseU1_101C0_002
import LovaszDenseU1_101C0_003
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_101C0_ok : ∀ row∈rows (![1,0,1] : PatternIndex) none,∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![1,0,1] : PatternIndex) none
  have h1:=prefix_step (![1,0,1] : PatternIndex) none 0 12 _ h0 LovaszDenseU1_101C0_000_ok
  have h2:=prefix_step (![1,0,1] : PatternIndex) none 12 12 _ h1 LovaszDenseU1_101C0_001_ok
  have h3:=prefix_step (![1,0,1] : PatternIndex) none 24 12 _ h2 LovaszDenseU1_101C0_002_ok
  have h4:=prefix_step (![1,0,1] : PatternIndex) none 36 12 _ h3 LovaszDenseU1_101C0_003_ok
  exact prefix_finish (![1,0,1] : PatternIndex) none 48 (by decide +kernel) h4
#print axioms LovaszDenseU1Branch_101C0_ok
end LovaszMin.DenseColour
