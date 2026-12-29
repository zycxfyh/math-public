import LovaszDenseU1_010C3_000
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_010C3_ok : ∀ row∈rows (![0,1,0] : PatternIndex) (some 2),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![0,1,0] : PatternIndex) (some 2)
  have h1:=prefix_step (![0,1,0] : PatternIndex) (some 2) 0 24 _ h0 LovaszDenseU1_010C3_000_ok
  exact prefix_finish (![0,1,0] : PatternIndex) (some 2) 24 (by decide +kernel) h1
#print axioms LovaszDenseU1Branch_010C3_ok
end LovaszMin.DenseColour
