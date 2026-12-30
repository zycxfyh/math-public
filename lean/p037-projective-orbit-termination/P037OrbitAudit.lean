import P037OrbitTermination
import Mathlib.Algebra.Field.ZMod
namespace P037Orbit.Audit
variable {K : Type*} [Field K]

/-- Canonical initial representatives of the exact original 15-coordinate map. -/
theorem lift_projective_iff (r s : K) (hr : r≠0) (hs : s≠0) :
    (∃ n, orbit (liftInitial r s) n=zeroState) ↔
      ∃ d : ℕ, s^(2^d)=1 := by
  apply original_projective_terminates_iff (liftInitial r s) r s 1 1
    hr hs one_ne_zero one_ne_zero
  rw [observe_liftInitial]
  ext <;> simp [scale,initial]

section FiniteControls
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The pure-power criterion cannot declare every nonzero parameter terminating:
    the order-three element over F7 realizes an actual permanent nonzero orbit. -/
theorem f7_not_two_power_order : ¬∃ d : ℕ,(2:ZMod 7)^(2^d)=1 := by
  intro h
  obtain ⟨n,hn⟩ := (lift_projective_iff (1:ZMod 7) 2 (by decide) (by decide)).mpr h
  exact f7_nonterminating n hn

/-- A genuine terminating parameter with order four. -/
theorem f5_two_power_order_control :
    (2:ZMod 5)^(2^2)=1 ∧ ∃ n, orbit (liftInitial (1:ZMod 5) 2) n=zeroState := by
  have h : (2:ZMod 5)^(2^2)=1 := by decide +kernel
  exact ⟨h,(lift_projective_iff (1:ZMod 5) 2 (by decide) (by decide)).mpr ⟨2,h⟩⟩
end FiniteControls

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
end P037Orbit.Audit

