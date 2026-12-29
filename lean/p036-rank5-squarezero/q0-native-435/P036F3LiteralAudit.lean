import P036F3LiteralExact
namespace P036F3Literal
open Q0Native
#check actual_exception
#check Conditions
#check PlenaryAt
#check rank_exact
#check exact8
#check guard_fails
#check source_constant_fails

theorem independent_no_seven:¬PlenaryAt m weight 7:=no_rank7
theorem independent_exact_first:TrainAt m weight 4 ∧ ¬TrainAt m weight 3:=
  ⟨rank_exact.1,rank_exact.2 3 (by decide)⟩
theorem independent_failure:(A (A (A v))) 0=1:=by decide
theorem independent_source_failure:(Hx 1 0 (Hx 1 0 ((2:K) • (v+J v)-v))) 2=2:=by decide

#print axioms actual_exception
#print axioms conditions
#print axioms generated
#print axioms p_idempotent
#print axioms exact8
#print axioms upper8
#print axioms no_rank7
#print axioms guard_fails
#print axioms source_constant_fails
#print axioms independent_no_seven
#print axioms independent_exact_first
#print axioms independent_failure
#print axioms independent_source_failure
end P036F3Literal
