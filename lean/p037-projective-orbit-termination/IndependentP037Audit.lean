import P037OrbitAudit
namespace P037Orbit.Audit
#check original_projective_terminates_iff
#print axioms step_scale
#print axioms regular_four_polynomial
#print axioms observe_originalF
#print axioms observe_liftInitial
#print axioms next_zero_of_obs_zero
#print axioms orbit_cycle_nonzero
#print axioms f7_nonterminating
#print axioms f3_first_zero_five
#print axioms f5_first_zero_seven
#print axioms f17_first_zero_fifteen
#print axioms regular_four
#print axioms regular_blocks
#print axioms regular_never_zero
#print axioms sigma_pow_eq_one_iff
#print axioms exceptional_neg_one
#print axioms exceptional_one
#print axioms original_projective_terminates_iff
#print axioms lift_projective_iff
#print axioms f7_not_two_power_order
#print axioms f5_two_power_order_control
#print axioms step_neg_one
#print axioms step_neg_one_two
#print axioms step_one_four
#print axioms orbit_add
#print axioms orbit_zero
#print axioms four_scale
#print axioms two_next_zero_of_y_zero
example : ∀ n, orbit (liftInitial (1:ZMod 7) 2) n ≠ zeroState := f7_nonterminating
example : ∃ n, orbit (liftInitial (1:ZMod 5) 2) n=zeroState :=
  f5_two_power_order_control.2
end P037Orbit.Audit
