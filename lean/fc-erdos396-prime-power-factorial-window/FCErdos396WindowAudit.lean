import FCErdos396Window
open Nat FCErdos396Blocks

namespace FCErdos396WindowAudit

example : padicValNat 3 ((12 : ℕ).descFactorial 6) =
    2+padicValNat 3 1+padicValNat 3 (3).factorial+padicValNat 3 (2).factorial := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact window_demand 3 2 1 3 5 (by decide) (by decide) (by decide) (by decide)

-- The offset must be strictly smaller than the block modulus:
-- for m=12 and d=p^a=3, the lower shifted term is 9.
theorem width_guard_necessary : padicValNat 3 (12-3) ≠ padicValNat 3 3 := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change padicValNat 3 9 ≠ padicValNat 3 3
  have h9 : padicValNat 3 9 = 2 := padicValNat.prime_pow (p := 3) 2
  rw [h9, padicValNat_self]
  decide +kernel

#print axioms valuation_shift_add
#print axioms valuation_shift_sub
#print axioms valuation_above
#print axioms valuation_below
#print axioms window_demand
#print axioms witness_full_window_demand
#print axioms width_guard_necessary
end FCErdos396WindowAudit
