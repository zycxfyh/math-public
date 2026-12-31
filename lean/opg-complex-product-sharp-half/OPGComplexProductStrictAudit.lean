import OPGComplexProductStrictEquality
import OPGComplexProductFixedWitness
open scoped BigOperators
open OPGComplexProduct

example : ‖(∏ i, fixedWitness 1 (1/4) i) - (finMean (fixedWitness 1 (1/4)))^3‖ <
    (∑ i, ‖fixedWitness 1 (1/4) i-finMean (fixedWitness 1 (1/4))‖^2)/2 := by
  apply fin_half_strict (by norm_num)
  · exact fixedWitness_unit 1 (1/4) (by norm_num) (by norm_num)
  · refine ⟨0,?_⟩
    rw [fixedWitness_mean]
    norm_num [fixedWitness]
#print axioms normSq_pos_of_ne_zero
#print axioms variance_nonnegative
#print axioms variance_positive_of_mem_ne
#print axioms energy_le_length
#print axioms nonconstant_mean_inside
#print axioms norm_mul_lt_pos_bound
#print axioms block_bound_strict
#print axioms block_energy_strict
#print axioms list_half_strict
#print axioms fin_half_strict
#print axioms equality_iff_all_mean
