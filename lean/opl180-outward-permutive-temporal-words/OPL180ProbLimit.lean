/- Static only. Geometric finite-event bounds imply no eventual constant
   Boolean trajectory. Direct standard Mathlib outer-measure monotonicity. -/
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Basic

namespace OPL180Prob
open Set MeasureTheory
open scoped ENNReal

def wordEvent {Ω : Type*} (Y : Nat → Ω → Bool)
    (start n : Nat) (target : Fin n → Bool) : Set Ω :=
  {ω | ∀ j : Fin n, Y (start + j.val) ω = target j}

def constantTail {Ω : Type*} (Y : Nat → Ω → Bool)
    (start : Nat) (b : Bool) : Set Ω :=
  {ω | ∀ t, start ≤ t → Y t ω = b}

def eventualConstant {Ω : Type*} (Y : Nat → Ω → Bool) : Set Ω :=
  {ω | ∃ start : Nat, ∃ b : Bool, ∀ t, start ≤ t → Y t ω = b}

/-- Only outer measure monotonicity is needed; no limit interchange
    or extra measurability assumption on the tail event. -/
theorem constant_tail_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Nat → Ω → Bool) (ρ : ℝ≥0∞) (hρ : ρ < 1)
    (hword : ∀ start n (b : Bool),
      μ (wordEvent Y start n (fun _ => b)) ≤ ρ ^ n)
    (start : Nat) (b : Bool) : μ (constantTail Y start b) = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) hρ
  intro n
  have hs : constantTail Y start b ⊆ wordEvent Y start n (fun _ => b) := by
    intro ω hω j
    exact hω (start + j.val) (Nat.le_add_right _ _)
  simpa using
    (measure_mono hs).trans (hword start n b)

theorem eventual_constant_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Nat → Ω → Bool) (ρ : ℝ≥0∞) (hρ : ρ < 1)
    (hword : ∀ start n (b : Bool),
      μ (wordEvent Y start n (fun _ => b)) ≤ ρ ^ n) :
    μ (eventualConstant Y) = 0 := by
  have he : eventualConstant Y = ⋃ start : Nat, ⋃ b : Bool, constantTail Y start b := by
    ext ω
    simp [eventualConstant, constantTail]
  rw [he]
  apply measure_iUnion_null
  intro start
  apply measure_iUnion_null
  intro b
  exact constant_tail_null μ Y ρ hρ hword start b

theorem ae_both_values {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Nat → Ω → Bool) (ρ : ℝ≥0∞) (hρ : ρ < 1)
    (hword : ∀ start n (b : Bool),
      μ (wordEvent Y start n (fun _ => b)) ≤ ρ ^ n) :
    ∀ᵐ ω ∂μ, ∀ b : Bool, ∀ start : Nat, ∃ t : Nat, start ≤ t ∧ Y t ω = b := by
  have h := measure_eq_zero_iff_ae_notMem.mp (eventual_constant_null μ Y ρ hρ hword)
  refine h.mono fun ω hω b s => ?_
  classical
  by_contra hn
  apply hω
  refine ⟨s, !b, ?_⟩
  intro t ht
  have hne : Y t ω ≠ b := fun h => hn ⟨t, ht, h⟩
  cases b <;> cases hy : Y t ω <;> simp_all

end OPL180Prob
