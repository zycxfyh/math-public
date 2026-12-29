import ProfileCubicControl
import Mathlib.Tactic.IntervalCases

namespace SparsePartition.RealPower
noncomputable section

def cubicOddCut : ℕ→ℕ
  | 0 => 385
  | 1 => 386
  | 2 => 387
  | 3 => 388
  | 4 => 390
  | 5 => 391
  | 6 => 392
  | 7 => 393
  | 8 => 395
  | 9 => 396
  | 10 => 397
  | 11 => 398
  | 12 => 400
  | 13 => 401
  | 14 => 402
  | 15 => 403
  | 16 => 405
  | 17 => 406
  | 18 => 407
  | 19 => 408
  | 20 => 409
  | 21 => 411
  | _ => 0

-- The finite certificate is only one crossing per missing part size.
-- All inequalities are exact integer/rational kernel computations.
lemma cubicOddCut_valid {q : ℕ} (hq : q≤21) :
    cubicCrossControl (623+2*q) (cubicOddCut q) := by
  interval_cases q <;>
    norm_num [cubicOddCut,cubicCrossControl,threeBalanced,threeCenterCap,F,g,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

theorem cubic_odd_bridge {q : ℕ} (hq : q≤21) :
    maximumValue 3 3 (623+2*q)=some (threeCenterCap 3 (623+2*q)) :=
  cubicCrossControl_max (cubicOddCut_valid hq)

#print axioms cubic_odd_bridge
end
end SparsePartition.RealPower
