/- Sharp complex product deviation: finite block algebra. Static candidate. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OPGComplexProduct

noncomputable def residual (k : ℕ) (a m : ℂ) : ℂ :=
  m + (k : ℂ) * (m - a)

theorem complex_norm_one : ‖(1 : ℂ)‖ = 1 := by
  simpa using Complex.norm_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)

theorem norm_mul_le_right {a : ℂ} (ha : ‖a‖ ≤ 1) (b : ℂ) :
    ‖a*b‖ ≤ ‖b‖ := by
  rw [Complex.norm_mul]
  simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg b)

theorem norm_power_le_one {a : ℂ} (ha : ‖a‖ ≤ 1) (k : ℕ) :
    ‖a^k‖ ≤ 1 := by
  induction k with
  | zero => simp [complex_norm_one]
  | succ k ih =>
    rw [pow_succ']
    exact (norm_mul_le_right ha (a^k)).trans ih

theorem block_step (k : ℕ) (a m : ℂ) :
    a^(k+1) * residual (k+1) a m - m*(a^k * residual k a m) =
      -(a^k * (((k+1 : ℕ) : ℂ) * (a-m)^2)) := by
  simp only [residual, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem block_step_norm (k : ℕ) (a m : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖a^(k+1) * residual (k+1) a m - m*(a^k * residual k a m)‖ ≤
      ((k+1 : ℕ) : ℝ) * Complex.normSq (a-m) := by
  rw [block_step, norm_neg]
  calc
    ‖a^k * (((k+1 : ℕ) : ℂ) * (a-m)^2)‖
        ≤ ‖(((k+1 : ℕ) : ℂ) * (a-m)^2)‖ :=
      norm_mul_le_right (norm_power_le_one ha k) _
    _ = ((k+1 : ℕ) : ℝ) * Complex.normSq (a-m) := by
      rw [Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow, Complex.sq_norm]

-- No restriction on the residual; only the two repeated/mean coordinates need lie in the disk.
theorem block_bound (k : ℕ) (a m : ℂ) (ha : ‖a‖ ≤ 1) (hm : ‖m‖ ≤ 1) :
    ‖a^k * residual k a m - m^(k+1)‖ ≤
      ((k : ℝ) * ((k+1 : ℕ) : ℝ) / 2) * Complex.normSq (a-m) := by
  induction k with
  | zero => simp [residual]
  | succ k ih =>
    change ‖a^(k+1) * residual (k+1) a m - m^((k+1)+1)‖ ≤
      (((k+1 : ℕ) : ℝ) * (((k+1)+1 : ℕ) : ℝ) / 2) * Complex.normSq (a-m)
    have e :
        a^(k+1) * residual (k+1) a m - m^((k+1)+1) =
          (a^(k+1) * residual (k+1) a m - m*(a^k * residual k a m)) +
            m*(a^k * residual k a m - m^(k+1)) := by
      rw [pow_succ' (m) (k+1)]
      ring
    rw [e]
    calc
      _ ≤ ‖a^(k+1) * residual (k+1) a m - m*(a^k * residual k a m)‖ +
          ‖m*(a^k * residual k a m - m^(k+1))‖ := norm_add_le _ _
      _ ≤ ((k+1 : ℕ) : ℝ) * Complex.normSq (a-m) +
          ((k : ℝ) * ((k+1 : ℕ) : ℝ) / 2) * Complex.normSq (a-m) :=
        add_le_add (block_step_norm k a m ha)
          ((norm_mul_le_right hm _).trans ih)
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; ring

theorem block_energy_identity (k : ℕ) (a m : ℂ) :
    (k : ℝ)*Complex.normSq a + Complex.normSq (residual k a m) -
      ((k+1 : ℕ) : ℝ)*Complex.normSq m =
        (k : ℝ)*((k+1 : ℕ) : ℝ)*Complex.normSq (a-m) := by
  simp only [residual, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, Nat.cast_add, Nat.cast_one]
  ring

theorem block_energy (k : ℕ) (a m : ℂ) (ha : ‖a‖ ≤ 1) (hm : ‖m‖ ≤ 1) :
    ‖a^k * residual k a m - m^(k+1)‖ ≤
      ((k : ℝ)*Complex.normSq a + Complex.normSq (residual k a m) -
        ((k+1 : ℕ) : ℝ)*Complex.normSq m) / 2 := by
  calc
    _ ≤ ((k : ℝ) * ((k+1 : ℕ) : ℝ) / 2) * Complex.normSq (a-m) :=
      block_bound k a m ha hm
    _ = _ := by rw [block_energy_identity]; ring

end OPGComplexProduct
