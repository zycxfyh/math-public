import LovaszDenseU1_101C4_000
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_101C4_ok : ∀ row∈rows (![1,0,1] : PatternIndex) (some 3),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![1,0,1] : PatternIndex) (some 3)
  have h1:=prefix_step (![1,0,1] : PatternIndex) (some 3) 0 24 _ h0 LovaszDenseU1_101C4_000_ok
  exact prefix_finish (![1,0,1] : PatternIndex) (some 3) 24 (by decide +kernel) h1
#print axioms LovaszDenseU1Branch_101C4_ok
end LovaszMin.DenseColour
