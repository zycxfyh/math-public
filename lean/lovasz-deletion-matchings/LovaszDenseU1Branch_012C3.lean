import LovaszDenseU1_012C3_000
import LovaszDenseU1_012C3_001
import LovaszDenseU1_012C3_002
import LovaszDenseU1_012C3_003
import LovaszDenseU1_012C3_004
import LovaszDenseU1_012C3_005
import LovaszDenseU1_012C3_006
import LovaszDenseU1_012C3_007
import LovaszDenseU1_012C3_008
import LovaszDenseU1_012C3_009
import LovaszDenseU1_012C3_010
import LovaszDenseU1_012C3_011
import LovaszDenseU1_012C3_012
import LovaszDenseU1_012C3_013
import LovaszDenseU1_012C3_014
import LovaszDenseU1_012C3_015
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_012C3_ok : ∀ row∈rows (![0,1,2] : PatternIndex) (some 2),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![0,1,2] : PatternIndex) (some 2)
  have h1:=prefix_step (![0,1,2] : PatternIndex) (some 2) 0 2 _ h0 LovaszDenseU1_012C3_000_ok
  have h2:=prefix_step (![0,1,2] : PatternIndex) (some 2) 2 2 _ h1 LovaszDenseU1_012C3_001_ok
  have h3:=prefix_step (![0,1,2] : PatternIndex) (some 2) 4 2 _ h2 LovaszDenseU1_012C3_002_ok
  have h4:=prefix_step (![0,1,2] : PatternIndex) (some 2) 6 2 _ h3 LovaszDenseU1_012C3_003_ok
  have h5:=prefix_step (![0,1,2] : PatternIndex) (some 2) 8 2 _ h4 LovaszDenseU1_012C3_004_ok
  have h6:=prefix_step (![0,1,2] : PatternIndex) (some 2) 10 2 _ h5 LovaszDenseU1_012C3_005_ok
  have h7:=prefix_step (![0,1,2] : PatternIndex) (some 2) 12 2 _ h6 LovaszDenseU1_012C3_006_ok
  have h8:=prefix_step (![0,1,2] : PatternIndex) (some 2) 14 2 _ h7 LovaszDenseU1_012C3_007_ok
  have h9:=prefix_step (![0,1,2] : PatternIndex) (some 2) 16 2 _ h8 LovaszDenseU1_012C3_008_ok
  have h10:=prefix_step (![0,1,2] : PatternIndex) (some 2) 18 2 _ h9 LovaszDenseU1_012C3_009_ok
  have h11:=prefix_step (![0,1,2] : PatternIndex) (some 2) 20 2 _ h10 LovaszDenseU1_012C3_010_ok
  have h12:=prefix_step (![0,1,2] : PatternIndex) (some 2) 22 2 _ h11 LovaszDenseU1_012C3_011_ok
  have h13:=prefix_step (![0,1,2] : PatternIndex) (some 2) 24 2 _ h12 LovaszDenseU1_012C3_012_ok
  have h14:=prefix_step (![0,1,2] : PatternIndex) (some 2) 26 2 _ h13 LovaszDenseU1_012C3_013_ok
  have h15:=prefix_step (![0,1,2] : PatternIndex) (some 2) 28 2 _ h14 LovaszDenseU1_012C3_014_ok
  have h16:=prefix_step (![0,1,2] : PatternIndex) (some 2) 30 2 _ h15 LovaszDenseU1_012C3_015_ok
  exact prefix_finish (![0,1,2] : PatternIndex) (some 2) 32 (by decide +kernel) h16
#print axioms LovaszDenseU1Branch_012C3_ok
end LovaszMin.DenseColour
