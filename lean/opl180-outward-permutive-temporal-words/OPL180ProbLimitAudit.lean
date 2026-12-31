import OPL180ProbLimit
open Set MeasureTheory
namespace OPL180Prob
#print axioms constant_tail_null
#print axioms eventual_constant_null
#print axioms ae_both_values

/-- At the endpoint, a constant Boolean trajectory actually is eventually constant. -/
theorem constant_trace_is_eventual (b : Bool) :
    () ∈ eventualConstant (fun (_ : Nat) (_ : Unit) => b) := by
  exact ⟨0, b, fun _ _ => rfl⟩
#print axioms constant_trace_is_eventual
end OPL180Prob
