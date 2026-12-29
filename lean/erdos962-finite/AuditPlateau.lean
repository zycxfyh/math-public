import Plateau962

open Erdos962Finite.Extension

noncomputable def independentK (n : ℕ) : ℕ := open scoped Classical in
  Nat.findGreatest (fun k => ∃ m ≤ n, ∀ i ∈ Set.Icc 1 k,
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (m+i)) n

theorem independent_spec (n d : ℕ) :
    independentK n = d ↔ Erdos962Finite.Original.k n = d := by
  classical
  unfold independentK Erdos962Finite.Original.k
  rw [Nat.findGreatest_eq_iff, Nat.findGreatest_eq_iff]
  rfl

theorem independentPlateau (n : ℕ) :
    independentK n = 209 ↔ 9176328 ≤ n ∧ n < 11687025 := by
  rw [independent_spec, plateau_iff]
  omega
theorem independentJump : independentK 11687025 = 238 :=
  (independent_spec _ _).mpr jump

example : independentK 9176327 ≠ 209 := by rw [Ne, independentPlateau]; omega
example : independentK 9176328 = 209 := (independentPlateau _).mpr (by decide)
example : independentK 11687024 = 209 := (independentPlateau _).mpr (by decide)
example : independentK 11687025 ≠ 209 := by rw [independentJump]; decide

#print axioms plateau_iff
#print axioms plateau_starts
#print axioms jump
#print axioms jump_starts
#print axioms independent_spec
#print axioms independentPlateau
#print axioms independentJump
