import LovaszDenseU1_121C4_000
import LovaszDenseU1_121C4_001
import LovaszDenseU1_121C4_002
import LovaszDenseU1_121C4_003
import LovaszDenseU1_121C4_004
import LovaszDenseU1_121C4_005
import LovaszDenseU1_121C4_006
import LovaszDenseU1_121C4_007
import LovaszDenseU1_121C4_008
import LovaszDenseU1_121C4_009
import LovaszDenseU1_121C4_010
import LovaszDenseU1_121C4_011
import LovaszDenseU1_121C4_012
import LovaszDenseU1_121C4_013
import LovaszDenseU1_121C4_014
import LovaszDenseU1_121C4_015
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_121C4_ok : ∀ row∈rows (![1,2,1] : PatternIndex) (some 3),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![1,2,1] : PatternIndex) (some 3)
  have h1:=prefix_step (![1,2,1] : PatternIndex) (some 3) 0 2 _ h0 LovaszDenseU1_121C4_000_ok
  have h2:=prefix_step (![1,2,1] : PatternIndex) (some 3) 2 2 _ h1 LovaszDenseU1_121C4_001_ok
  have h3:=prefix_step (![1,2,1] : PatternIndex) (some 3) 4 2 _ h2 LovaszDenseU1_121C4_002_ok
  have h4:=prefix_step (![1,2,1] : PatternIndex) (some 3) 6 2 _ h3 LovaszDenseU1_121C4_003_ok
  have h5:=prefix_step (![1,2,1] : PatternIndex) (some 3) 8 2 _ h4 LovaszDenseU1_121C4_004_ok
  have h6:=prefix_step (![1,2,1] : PatternIndex) (some 3) 10 2 _ h5 LovaszDenseU1_121C4_005_ok
  have h7:=prefix_step (![1,2,1] : PatternIndex) (some 3) 12 2 _ h6 LovaszDenseU1_121C4_006_ok
  have h8:=prefix_step (![1,2,1] : PatternIndex) (some 3) 14 2 _ h7 LovaszDenseU1_121C4_007_ok
  have h9:=prefix_step (![1,2,1] : PatternIndex) (some 3) 16 2 _ h8 LovaszDenseU1_121C4_008_ok
  have h10:=prefix_step (![1,2,1] : PatternIndex) (some 3) 18 2 _ h9 LovaszDenseU1_121C4_009_ok
  have h11:=prefix_step (![1,2,1] : PatternIndex) (some 3) 20 2 _ h10 LovaszDenseU1_121C4_010_ok
  have h12:=prefix_step (![1,2,1] : PatternIndex) (some 3) 22 2 _ h11 LovaszDenseU1_121C4_011_ok
  have h13:=prefix_step (![1,2,1] : PatternIndex) (some 3) 24 2 _ h12 LovaszDenseU1_121C4_012_ok
  have h14:=prefix_step (![1,2,1] : PatternIndex) (some 3) 26 2 _ h13 LovaszDenseU1_121C4_013_ok
  have h15:=prefix_step (![1,2,1] : PatternIndex) (some 3) 28 2 _ h14 LovaszDenseU1_121C4_014_ok
  have h16:=prefix_step (![1,2,1] : PatternIndex) (some 3) 30 2 _ h15 LovaszDenseU1_121C4_015_ok
  exact prefix_finish (![1,2,1] : PatternIndex) (some 3) 32 (by decide +kernel) h16
#print axioms LovaszDenseU1Branch_121C4_ok
end LovaszMin.DenseColour
