import ProfileCubicControl
import Mathlib.Tactic.IntervalCases

namespace SparsePartition.RealPower
noncomputable section

def cubicEvenCut : ℕ→ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 11
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 16
  | 14 => 17
  | 15 => 18
  | 16 => 19
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | _ => 0

-- The finite certificate is only one crossing per missing part size.
-- All inequalities are exact integer/rational kernel computations.
lemma cubicEvenCut_valid {q : ℕ} (hq0 : 1≤q) (hq : q≤21) :
    cubicCrossControl (2*q) (cubicEvenCut q) := by
  interval_cases q <;>
    norm_num [cubicEvenCut,cubicCrossControl,threeBalanced,threeCenterCap,F,g,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

theorem cubic_even_small {q : ℕ} (hq0 : 1≤q) (hq : q≤21) :
    maximumValue 3 3 (2*q)=some (threeCenterCap 3 (2*q)) :=
  cubicCrossControl_max (cubicEvenCut_valid hq0 hq)

#print axioms cubic_even_small
end
end SparsePartition.RealPower
