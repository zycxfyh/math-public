import LovaszDenseU1_111C4_000
import LovaszDenseU1_111C4_001
import LovaszDenseU1_111C4_002
import LovaszDenseU1_111C4_003
import LovaszDenseU1_111C4_004
import LovaszDenseU1_111C4_005
import LovaszDenseU1_111C4_006
import LovaszDenseU1_111C4_007
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_111C4_ok : ∀ row∈rows (![1,1,1] : PatternIndex) (some 3),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![1,1,1] : PatternIndex) (some 3)
  have h1:=prefix_step (![1,1,1] : PatternIndex) (some 3) 0 6 _ h0 LovaszDenseU1_111C4_000_ok
  have h2:=prefix_step (![1,1,1] : PatternIndex) (some 3) 6 6 _ h1 LovaszDenseU1_111C4_001_ok
  have h3:=prefix_step (![1,1,1] : PatternIndex) (some 3) 12 6 _ h2 LovaszDenseU1_111C4_002_ok
  have h4:=prefix_step (![1,1,1] : PatternIndex) (some 3) 18 6 _ h3 LovaszDenseU1_111C4_003_ok
  have h5:=prefix_step (![1,1,1] : PatternIndex) (some 3) 24 6 _ h4 LovaszDenseU1_111C4_004_ok
  have h6:=prefix_step (![1,1,1] : PatternIndex) (some 3) 30 6 _ h5 LovaszDenseU1_111C4_005_ok
  have h7:=prefix_step (![1,1,1] : PatternIndex) (some 3) 36 6 _ h6 LovaszDenseU1_111C4_006_ok
  have h8:=prefix_step (![1,1,1] : PatternIndex) (some 3) 42 6 _ h7 LovaszDenseU1_111C4_007_ok
  exact prefix_finish (![1,1,1] : PatternIndex) (some 3) 48 (by decide +kernel) h8
#print axioms LovaszDenseU1Branch_111C4_ok
end LovaszMin.DenseColour
