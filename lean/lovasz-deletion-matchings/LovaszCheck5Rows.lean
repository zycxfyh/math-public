import LovaszRow5_0
import LovaszRow5_1
import LovaszRow5_2
import LovaszRow5_3
import LovaszRow5_4
import LovaszRow5_5
import LovaszRow5_6
import LovaszRow5_7
import LovaszRow5_8
import LovaszRow5_9
import LovaszRow5_10
import LovaszRow5_11
import LovaszRow5_12
import LovaszRow5_13
import LovaszRow5_14
namespace LovaszMin
theorem check_5 : check 5 = true := by
  apply check_from_rows 5 15 (by decide +kernel)
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> first | exact checkRow_5_0 | exact checkRow_5_1 | exact checkRow_5_2 | exact checkRow_5_3 | exact checkRow_5_4 | exact checkRow_5_5 | exact checkRow_5_6 | exact checkRow_5_7 | exact checkRow_5_8 | exact checkRow_5_9 | exact checkRow_5_10 | exact checkRow_5_11 | exact checkRow_5_12 | exact checkRow_5_13 | exact checkRow_5_14
#print axioms check_5
end LovaszMin
