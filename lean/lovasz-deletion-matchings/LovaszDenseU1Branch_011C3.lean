import LovaszDenseU1_011C3_000
import LovaszDenseU1_011C3_001
import LovaszDenseU1_011C3_002
import LovaszDenseU1_011C3_003
import LovaszDenseU1_011C3_004
import LovaszDenseU1_011C3_005
import LovaszDenseU1_011C3_006
import LovaszDenseU1_011C3_007
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_011C3_ok : ∀ row∈rows (![0,1,1] : PatternIndex) (some 2),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![0,1,1] : PatternIndex) (some 2)
  have h1:=prefix_step (![0,1,1] : PatternIndex) (some 2) 0 6 _ h0 LovaszDenseU1_011C3_000_ok
  have h2:=prefix_step (![0,1,1] : PatternIndex) (some 2) 6 6 _ h1 LovaszDenseU1_011C3_001_ok
  have h3:=prefix_step (![0,1,1] : PatternIndex) (some 2) 12 6 _ h2 LovaszDenseU1_011C3_002_ok
  have h4:=prefix_step (![0,1,1] : PatternIndex) (some 2) 18 6 _ h3 LovaszDenseU1_011C3_003_ok
  have h5:=prefix_step (![0,1,1] : PatternIndex) (some 2) 24 6 _ h4 LovaszDenseU1_011C3_004_ok
  have h6:=prefix_step (![0,1,1] : PatternIndex) (some 2) 30 6 _ h5 LovaszDenseU1_011C3_005_ok
  have h7:=prefix_step (![0,1,1] : PatternIndex) (some 2) 36 6 _ h6 LovaszDenseU1_011C3_006_ok
  have h8:=prefix_step (![0,1,1] : PatternIndex) (some 2) 42 6 _ h7 LovaszDenseU1_011C3_007_ok
  exact prefix_finish (![0,1,1] : PatternIndex) (some 2) 48 (by decide +kernel) h8
#print axioms LovaszDenseU1Branch_011C3_ok
end LovaszMin.DenseColour
