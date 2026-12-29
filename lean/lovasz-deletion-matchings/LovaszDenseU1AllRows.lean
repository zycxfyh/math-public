import LovaszDenseU1Branch_000C2
import LovaszDenseU1Branch_001C3
import LovaszDenseU1Branch_010C0
import LovaszDenseU1Branch_010C1
import LovaszDenseU1Branch_010C2
import LovaszDenseU1Branch_010C3
import LovaszDenseU1Branch_010C4
import LovaszDenseU1Branch_011C3
import LovaszDenseU1Branch_012C3
import LovaszDenseU1Branch_020C2
import LovaszDenseU1Branch_021C3
import LovaszDenseU1Branch_100C2
import LovaszDenseU1Branch_101C0
import LovaszDenseU1Branch_101C1
import LovaszDenseU1Branch_101C2
import LovaszDenseU1Branch_101C3
import LovaszDenseU1Branch_101C4
import LovaszDenseU1Branch_102C2
import LovaszDenseU1Branch_110C4
import LovaszDenseU1Branch_111C4
import LovaszDenseU1Branch_112C4
import LovaszDenseU1Branch_121C4
import LovaszDenseU1Branch_200C2
import LovaszDenseU1Branch_201C3
import LovaszDenseU1Branch_210C4
namespace LovaszMin.DenseColour
open LovaszDenseWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem all_rows : ∀ p c row,row∈rows p c→∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  intro p c
  have hp:p=(![p 0,p 1,p 2]:PatternIndex):=by funext j; fin_cases j <;> rfl
  rw [hp]
  generalize p 0=a
  generalize p 1=b
  generalize p 2=d
  cases c with
  | none =>
    fin_cases a <;> fin_cases b <;> fin_cases d
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_010C0_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_101C0_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
  | some i =>
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases i
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_000C2_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_001C3_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_010C1_ok
    · exact LovaszDenseU1Branch_010C2_ok
    · exact LovaszDenseU1Branch_010C3_ok
    · exact LovaszDenseU1Branch_010C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_011C3_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_012C3_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_020C2_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_021C3_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_100C2_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_101C1_ok
    · exact LovaszDenseU1Branch_101C2_ok
    · exact LovaszDenseU1Branch_101C3_ok
    · exact LovaszDenseU1Branch_101C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_102C2_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_110C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_111C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_112C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_121C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_200C2_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_201C3_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact LovaszDenseU1Branch_210C4_ok
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
    · exact prefix_finish _ _ 0 (by decide +kernel) (prefix_zero _ _)
#print axioms all_rows
end LovaszMin.DenseColour
