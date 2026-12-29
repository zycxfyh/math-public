import P10SharpFieldResult
import Mathlib.Algebra.Field.ZMod
open Q0Native
#check P10SharpField.every_field_sharp10
#check P10SharpField.exact_rank10_2
#check P10SharpField.exact_rank10_3
#check P10SharpField.rank_exact
section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem field13_actual_q2:
    IsLeast {r:ℕ|PlenaryAt (P10SharpField.m (1/2:ZMod 13)) P10SharpField.weight r} 10:=
  P10SharpField.exact_rank10_2 (by decide) (by decide) (by decide)
end
section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem field5_actual_q3:
    IsLeast {r:ℕ|PlenaryAt (P10SharpField.m (1:ZMod 5)) P10SharpField.weight r} 10:=
  P10SharpField.exact_rank10_3 (by decide) (by decide) (by decide)
end
#print axioms field13_actual_q2
#print axioms field5_actual_q3
#print axioms P10SharpField.every_field_sharp10
#print axioms P10SharpField.generated
#print axioms P10SharpField.rank_exact
#print axioms P10SharpField.no_rank9_2
#print axioms P10SharpField.no_rank9_3
#print axioms P10NativeGuardOriginal.original_plenary_rank_at_most_ten
