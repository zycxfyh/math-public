import HLOrbitFiber
import HLOrbitRound
open HLHalf
open HLHalf.Fiber
#print axioms zeroRows_quotDist
#print axioms zeroCodes_dist
#print axioms restrict_orbit
#print axioms restrict_onto
#print axioms restrict_forward
#print axioms restrict_reverse
#print axioms HLHalf.Round.rounded_grid_bounds
#print axioms HLHalf.Round.signed_perturb_two
#print axioms HLHalf.Round.scalar_floor_error
#print axioms HLHalf.Round.rounded_signed_two
#print axioms HLHalf.Round.signed_scale
example : quotDist (zeroRows [1,2]) (zeroRows [-1,-2]) = 0 := by decide
example : quotDist (zeroRows [1,2]) (zeroRows [1,-2]) = 4 := by decide
example : HLHalf.Round.l1 (HLHalf.Round.round 1 (0 : HLHalf.Round.Vec 1)) 0 = 0 := by
  simp [HLHalf.Round.l1, HLHalf.Round.round]
