import P10PeriodTwoResult
import Mathlib.Algebra.Field.ZMod
open Q0Native P10PeriodTwo
#check P10PeriodTwo.actual_period_two_rank7
#check P10PeriodTwo.exact7
section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
theorem period_two_F3:IsLeast {r:ℕ|PlenaryAt (mNeg (K:=ZMod 3)) P10SharpField.weight r} 7:=
  exact7 (by decide)
end
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem period_two_F5:IsLeast {r:ℕ|PlenaryAt (mNeg (K:=ZMod 5)) P10SharpField.weight r} 7:=
  exact7 (by decide)
end
#print axioms P10PeriodTwo.actual_period_two_rank7
#print axioms P10PeriodTwo.upper7
#print axioms P10PeriodTwo.no_rank6
#print axioms period_two_F3
#print axioms period_two_F5
