/- Independent import-only audit of the frozen sharp complex product result. Candidate, not yet run. -/
import OPGComplexProductOriginal

open scoped BigOperators
open OPGComplexProduct

-- Literal statement consumer, not a different mean or a restricted tuple family.
example (n : ℕ) (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖(∏ i, z i) - ((∑ i, z i) / (n : ℂ))^n‖ ≤
      (1/2 : ℝ) * (∑ i, ‖z i - (∑ j, z j) / (n : ℂ)‖^2) := by
  simpa only [finMean] using half_works n hn z hz

example (c : ℝ) (hc : Universal c) : (1/2 : ℝ) ≤ c := half_best c hc
example : ¬ Universal (1/3) := smaller_constant_fails

#print axioms OPGComplexProduct.complex_norm_one
#print axioms OPGComplexProduct.norm_mul_le_right
#print axioms OPGComplexProduct.norm_power_le_one
#print axioms OPGComplexProduct.block_step
#print axioms OPGComplexProduct.block_step_norm
#print axioms OPGComplexProduct.block_bound
#print axioms OPGComplexProduct.block_energy_identity
#print axioms OPGComplexProduct.block_energy
#print axioms OPGComplexProduct.energy_cons
#print axioms OPGComplexProduct.sum_norm_le_length
#print axioms OPGComplexProduct.sum_eq_length_mean
#print axioms OPGComplexProduct.mean_norm_le_one
#print axioms OPGComplexProduct.energy_bound
#print axioms OPGComplexProduct.variance_expand
#print axioms OPGComplexProduct.variance_at_mean
#print axioms OPGComplexProduct.list_half_bound
#print axioms OPGComplexProduct.fin_half_bound
#print axioms OPGComplexProduct.half_works
#print axioms OPGComplexProduct.witness_unit
#print axioms OPGComplexProduct.witness_zero
#print axioms OPGComplexProduct.witness_error
#print axioms OPGComplexProduct.witness_variance
#print axioms OPGComplexProduct.half_best
#print axioms OPGComplexProduct.smaller_constant_fails
#print axioms OPGComplexProduct.original_positive_answer
#print axioms OPGComplexProduct.exact_sharp_constant
