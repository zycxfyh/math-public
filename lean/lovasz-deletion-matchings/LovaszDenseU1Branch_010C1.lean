import LovaszDenseU1_010C1_000
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_010C1_ok : ∀ row∈rows (![0,1,0] : PatternIndex) (some 0),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![0,1,0] : PatternIndex) (some 0)
  have h1:=prefix_step (![0,1,0] : PatternIndex) (some 0) 0 8 _ h0 LovaszDenseU1_010C1_000_ok
  exact prefix_finish (![0,1,0] : PatternIndex) (some 0) 8 (by decide +kernel) h1
#print axioms LovaszDenseU1Branch_010C1_ok
end LovaszMin.DenseColour
