import PC653LocalExact
import PC653TorusMoment

namespace PC653
theorem fresh_initial (n : ℕ) (hn : 3 ≤ n) :
    hamming (old n hn) (new n hn) = 1 := initial_hamming n hn

theorem fresh_n3 (J : Config (Site 3) → Config (Site 3) → ℝ)
    (hJ : OutputCoupling (old 3 (by decide)) (new 3 (by decide))
      (prob (by decide) (old 3 (by decide))) (prob (by decide) (new 3 (by decide))) J) :
    (383/360:ℝ) ≤ jointMoment J hamming := by
  have h := critical_hamming_obstruction 3 (by decide) J hJ
  norm_num at h
  exact h

theorem fresh_no_nonexpansion (n : ℕ) (hn : 3 ≤ n)
    (J : Config (Site n) → Config (Site n) → ℝ)
    (hJ : OutputCoupling (old n hn) (new n hn)
      (prob hn (old n hn)) (prob hn (new n hn)) J) :
    ¬jointMoment J hamming ≤ hamming (old n hn) (new n hn) := by
  intro he
  rw [initial_hamming] at he
  have h := critical_hamming_obstruction n hn J hJ
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpos : 0 < (23/40:ℝ)/((n:ℝ)^2) :=
    div_pos (by norm_num) (pow_pos hn0 _)
  linarith
#print axioms fresh_initial
#print axioms fresh_n3
#print axioms fresh_no_nonexpansion
end PC653
#print axioms PC653Numeric.tv_upper
#print axioms PC653Numeric.tv_eq_iff
#print axioms PC653Numeric.coupling_mismatch
