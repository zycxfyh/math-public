import LovaszDenseU1_100C2_000
import LovaszDenseU1_100C2_001
import LovaszDenseU1_100C2_002
import LovaszDenseU1_100C2_003
import LovaszDenseU1_100C2_004
import LovaszDenseU1_100C2_005
import LovaszDenseU1_100C2_006
import LovaszDenseU1_100C2_007
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_100C2_ok : ∀ row∈rows (![1,0,0] : PatternIndex) (some 1),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![1,0,0] : PatternIndex) (some 1)
  have h1:=prefix_step (![1,0,0] : PatternIndex) (some 1) 0 6 _ h0 LovaszDenseU1_100C2_000_ok
  have h2:=prefix_step (![1,0,0] : PatternIndex) (some 1) 6 6 _ h1 LovaszDenseU1_100C2_001_ok
  have h3:=prefix_step (![1,0,0] : PatternIndex) (some 1) 12 6 _ h2 LovaszDenseU1_100C2_002_ok
  have h4:=prefix_step (![1,0,0] : PatternIndex) (some 1) 18 6 _ h3 LovaszDenseU1_100C2_003_ok
  have h5:=prefix_step (![1,0,0] : PatternIndex) (some 1) 24 6 _ h4 LovaszDenseU1_100C2_004_ok
  have h6:=prefix_step (![1,0,0] : PatternIndex) (some 1) 30 6 _ h5 LovaszDenseU1_100C2_005_ok
  have h7:=prefix_step (![1,0,0] : PatternIndex) (some 1) 36 6 _ h6 LovaszDenseU1_100C2_006_ok
  have h8:=prefix_step (![1,0,0] : PatternIndex) (some 1) 42 6 _ h7 LovaszDenseU1_100C2_007_ok
  exact prefix_finish (![1,0,0] : PatternIndex) (some 1) 48 (by decide +kernel) h8
#print axioms LovaszDenseU1Branch_100C2_ok
end LovaszMin.DenseColour
