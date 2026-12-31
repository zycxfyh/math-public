/- Fresh anonymous typed consumer of the literal symmetric-radius theorem.
   Right-copy radius one at time t reads actual site i+t. The finite-cylinder
   law guarantees both values arbitrarily far along every positive ray. -/
import OPL180CylinderOriginal
namespace IndependentOPL180CylinderFresh
open OPL180 OPL180Prob IndependentOPL180Fresh Set MeasureTheory
open scoped ENNReal

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Int → Ω → Bool) (p0 p1 : ℝ≥0∞)
    (hnorm : p0+p1=1) (h0 : p0<1) (h1 : p1<1)
    (hLaw : CylinderLaw μ X (fun _ => bernoulliWeights p0 p1)) :
    ∀ᵐ ω ∂μ, ∀ i : Int, ∀ b : Bool, ∀ s : Nat,
      ∃ t : Nat, s ≤ t ∧ X (i+(t : Int)) ω = b := by
  have h := symmetric_bernoulli_cylinders_ae_both μ X p0 p1 hnorm h0 h1
    hLaw 1 (by decide) (rightCopy 2) (rightCopy_permutive 2)
  refine h.mono fun ω hω i b s => ?_
  obtain ⟨t,ht,he⟩ := hω i b s
  refine ⟨t,ht,?_⟩
  rw [← exact_run_iterate, run_rightCopy] at he
  simpa [boundary] using he

end IndependentOPL180CylinderFresh
