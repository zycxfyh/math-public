/- Static only. Literal symmetric-radius CA consumer of the finite-cylinder
   law. This does not construct or identify Mathlib's canonical infinitePi. -/
import OPL180CylinderBound
import IndependentOPL180Fresh
import Mathlib.Data.Fintype.BigOperators

namespace OPL180Prob
open OPL180 IndependentOPL180Fresh Set MeasureTheory
open scoped ENNReal BigOperators

def bernoulliWeights (p0 p1 : ℝ≥0∞) : Bool → ℝ≥0∞
  | false => p0
  | true => p1

theorem bernoulli_weights_sum (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) :
    (∑ b : Bool, bernoulliWeights p0 p1 b) = 1 := by
  rw [Fintype.sum_bool, add_comm]
  exact h

theorem bernoulli_weight_le_max (p0 p1 : ℝ≥0∞) (b : Bool) :
    bernoulliWeights p0 p1 b ≤ max p0 p1 := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Homogeneous, non-degenerate Bernoulli finite cylinders on a given Measure.
    Both values recur a.e. in the actual standard symmetric-radius update. -/
theorem symmetric_bernoulli_cylinders_ae_both {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (p0 p1 : ℝ≥0∞)
    (hnorm : p0 + p1 = 1) (h0 : p0 < 1) (h1 : p1 < 1)
    (hLaw : CylinderLaw μ X (fun _ => bernoulliWeights p0 p1))
    (d : Nat) (hd : 0 < d) (f : LocalRule (2*d)) (hf : RightPermutive f) :
    ∀ᵐ ω ∂μ, ∀ i : Int, ∀ b : Bool, ∀ start : Nat,
      ∃ t : Nat, start ≤ t ∧ ((symmetricStep d f)^[t] (fun z => X z ω)) i = b := by
  have h := cylinder_initial_ae_both μ X (fun _ => bernoulliWeights p0 p1)
    (max p0 p1) (max_lt_iff.mpr ⟨h0,h1⟩) hLaw
    (fun _ => bernoulli_weights_sum p0 p1 hnorm)
    (fun _ => bernoulli_weight_le_max p0 p1) f hf (d : Int)
    (by omega)
  refine h.mono fun ω hω i b start => ?_
  obtain ⟨t,ht,he⟩ := hω i b start
  refine ⟨t,ht,?_⟩
  rw [← exact_run_iterate]
  exact he

end OPL180Prob
