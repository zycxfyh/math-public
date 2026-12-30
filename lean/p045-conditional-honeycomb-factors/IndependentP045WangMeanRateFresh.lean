/- Independent scalar consumer/negative controls. UNCOMPILED. -/
import P045WangMeanRate
namespace P045MeanFresh
open P045

/-- Exact single-rate equality: positive count, full slack budget. -/
theorem positive_accounting_control :
    (10:ℝ) - 10*(1/(2*2))≤60/8 := by
  simpa only [show (4:ℝ)/2=2 by norm_num] using (mean_rate_from_accounting 10 8 50 0 60 4 4 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro E _ h; linarith))

/-- This true refutation only guards the scalar algebra, not a tiling. -/
theorem missing_positive_count_control :
    ¬((1:ℝ) - 1*(0/(1*1))≤0/0) := by norm_num

theorem missing_slack_control :
    ¬((10:ℝ) - 10*(0/(2*2))≤60/8) := by norm_num

/-- An actual 1/R sequence is a direct consumer of the epsilon lemma. -/
theorem simple_rate_consumer :
    ∀ ε : ℝ,0<ε → ∃ R1 : ℝ,∀ R : ℝ,R1≤R → 10-ε≤10-10*(1/(2*R)) :=
  eventual_lower_of_rate (fun R => 10-10*(1/(2*R))) 10 2 1 0 (by norm_num)
    (fun _ _ _ => le_rfl)

#print axioms positive_accounting_control
#print axioms missing_positive_count_control
#print axioms missing_slack_control
#print axioms simple_rate_consumer
#print axioms P045.factor0_original_epsilon
#print axioms P045.factor1_original_epsilon
end P045MeanFresh
