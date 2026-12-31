import FCErdos396PowerBarrier
open Nat FCErdos396Blocks

namespace FCErdos396BlockAudit

-- These are exact central-binomial valuations via the native digit identity.
theorem supply3_five : supply 3 5 = 2 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have H := supply_digit_balance 3 5
  have h₁ : ds 3 (2*5) = 2 := by decide +kernel
  have h₂ : ds 3 5 = 3 := by decide +kernel
  rw [h₁,h₂] at H
  omega

theorem supply3_one : supply 3 1 = 0 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact supply_zero_of_small 3 1 (by decide)

theorem supply3_two : supply 3 2 = 1 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have H := supply_digit_balance 3 2
  have h₁ : ds 3 (2*2) = 2 := by decide +kernel
  have h₂ : ds 3 2 = 2 := by decide +kernel
  rw [h₁,h₂] at H
  omega

example : supply 3 (3^2*1+2) = supply 3 1 + supply 3 2 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact supply_prime_power_split 3 2 1 2 (by decide)

example : supply 3 (3^1*1+2) ≠ supply 3 1 + supply 3 2 := by
  change supply 3 5 ≠ supply 3 1 + supply 3 2
  rw [supply3_five, supply3_one, supply3_two]
  decide +kernel

#print axioms digit_sum_block
#print axioms supply_digit_balance
#print axioms supply_prime_power_split
#print axioms supply_le_log
#print axioms supply_zero_of_small
#print axioms witness_positive
#print axioms term_dvd_descFactorial
#print axioms witness_power_split_demand
#print axioms witness_power_block_bound
#print axioms witness_large_prime_power_bound
#print axioms witness_large_odd_prime_power_bound
#print axioms supply3_five
#print axioms supply3_one
#print axioms supply3_two
end FCErdos396BlockAudit
