/- P045 independent sharp-factor consumer, UNCOMPILED. -/
import P045ScalarSharpness
namespace P045SharpFresh
open P045

theorem prior0_le_exact : factor0≤exactA := by
  apply exactA_greatest.2
  intro I _ w A h _ k hk P hP E hE hs
  exact finite_factor0 w A h k hk P hP E hE hs

theorem prior1_le_exact : factor1≤exactB := by
  apply exactB_greatest.2
  intro I _ w A h hc k hk P hP E hE hs
  exact finite_factor1 w A h (hc rfl) k hk P hP E hE hs

theorem original_factor_strict : wangRho<exactA :=
  factor0_strictly_improves_wang.trans_le prior0_le_exact

/-- The unaugmented extremizer need not satisfy the extra cap. -/
theorem cap_missing_at_extremalA : ¬extremalA 6≤9/8*(1:ℝ) := by
  norm_num [extremalA]

theorem exactA_negative :
    ¬AdmissibleFiniteFactor false (exactA+1/1000000) :=
  largerA_rejected (by linarith)
theorem exactB_negative :
    ¬AdmissibleFiniteFactor true (exactB+1/1000000) :=
  largerB_rejected (by linarith)

#print axioms prior0_le_exact
#print axioms prior1_le_exact
#print axioms original_factor_strict
#print axioms cap_missing_at_extremalA
#print axioms exactA_negative
#print axioms exactB_negative
#print axioms P045.extremalA_equality
#print axioms P045.extremalB_equality
#print axioms P045.exactA_greatest
#print axioms P045.exactB_greatest
end P045SharpFresh
