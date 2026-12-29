import LovaszDenseU1_200C2_000
import LovaszDenseU1_200C2_001
import LovaszDenseU1_200C2_002
import LovaszDenseU1_200C2_003
import LovaszDenseU1_200C2_004
import LovaszDenseU1_200C2_005
import LovaszDenseU1_200C2_006
import LovaszDenseU1_200C2_007
import LovaszDenseU1_200C2_008
import LovaszDenseU1_200C2_009
import LovaszDenseU1_200C2_010
import LovaszDenseU1_200C2_011
import LovaszDenseU1_200C2_012
import LovaszDenseU1_200C2_013
import LovaszDenseU1_200C2_014
import LovaszDenseU1_200C2_015
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem LovaszDenseU1Branch_200C2_ok : ∀ row∈rows (![2,0,0] : PatternIndex) (some 1),∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  have h0:=prefix_zero (![2,0,0] : PatternIndex) (some 1)
  have h1:=prefix_step (![2,0,0] : PatternIndex) (some 1) 0 2 _ h0 LovaszDenseU1_200C2_000_ok
  have h2:=prefix_step (![2,0,0] : PatternIndex) (some 1) 2 2 _ h1 LovaszDenseU1_200C2_001_ok
  have h3:=prefix_step (![2,0,0] : PatternIndex) (some 1) 4 2 _ h2 LovaszDenseU1_200C2_002_ok
  have h4:=prefix_step (![2,0,0] : PatternIndex) (some 1) 6 2 _ h3 LovaszDenseU1_200C2_003_ok
  have h5:=prefix_step (![2,0,0] : PatternIndex) (some 1) 8 2 _ h4 LovaszDenseU1_200C2_004_ok
  have h6:=prefix_step (![2,0,0] : PatternIndex) (some 1) 10 2 _ h5 LovaszDenseU1_200C2_005_ok
  have h7:=prefix_step (![2,0,0] : PatternIndex) (some 1) 12 2 _ h6 LovaszDenseU1_200C2_006_ok
  have h8:=prefix_step (![2,0,0] : PatternIndex) (some 1) 14 2 _ h7 LovaszDenseU1_200C2_007_ok
  have h9:=prefix_step (![2,0,0] : PatternIndex) (some 1) 16 2 _ h8 LovaszDenseU1_200C2_008_ok
  have h10:=prefix_step (![2,0,0] : PatternIndex) (some 1) 18 2 _ h9 LovaszDenseU1_200C2_009_ok
  have h11:=prefix_step (![2,0,0] : PatternIndex) (some 1) 20 2 _ h10 LovaszDenseU1_200C2_010_ok
  have h12:=prefix_step (![2,0,0] : PatternIndex) (some 1) 22 2 _ h11 LovaszDenseU1_200C2_011_ok
  have h13:=prefix_step (![2,0,0] : PatternIndex) (some 1) 24 2 _ h12 LovaszDenseU1_200C2_012_ok
  have h14:=prefix_step (![2,0,0] : PatternIndex) (some 1) 26 2 _ h13 LovaszDenseU1_200C2_013_ok
  have h15:=prefix_step (![2,0,0] : PatternIndex) (some 1) 28 2 _ h14 LovaszDenseU1_200C2_014_ok
  have h16:=prefix_step (![2,0,0] : PatternIndex) (some 1) 30 2 _ h15 LovaszDenseU1_200C2_015_ok
  exact prefix_finish (![2,0,0] : PatternIndex) (some 1) 32 (by decide +kernel) h16
#print axioms LovaszDenseU1Branch_200C2_ok
end LovaszMin.DenseColour
