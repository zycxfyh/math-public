/- Strict block estimate, reusing the previously accepted non-strict block bound. -/
import OPGComplexProductOriginal

namespace OPGComplexProduct

theorem normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hz) 2

theorem variance_nonnegative (xs : List ℂ) (m : ℂ) : 0 ≤ variance xs m := by
  induction xs with
  | nil => simp [variance]
  | cons x xs ih =>
    change 0 ≤ Complex.normSq (x-m) + variance xs m
    exact add_nonneg (Complex.normSq_nonneg _) ih

theorem variance_positive_of_mem_ne {xs : List ℂ} {m z : ℂ}
    (hz : z ∈ xs) (hne : z ≠ m) : 0 < variance xs m := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    change 0 < Complex.normSq (x-m) + variance xs m
    rcases List.mem_cons.mp hz with rfl | ht
    · exact add_pos_of_pos_of_nonneg (normSq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        (variance_nonnegative xs m)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (ih ht)

theorem energy_le_length (xs : List ℂ) (hu : ∀ z ∈ xs, ‖z‖ ≤ 1) :
    energy xs ≤ (xs.length:ℝ) := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    have hx := hu x (by simp)
    have hh : Complex.normSq x ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have hh := mul_le_mul_of_nonneg_right hx (norm_nonneg x)
      nlinarith only [hh,hx]
    have ht := ih (fun z hz => hu z (by simp [hz]))
    rw [energy_cons,List.length_cons,Nat.cast_succ]
    linarith

theorem nonconstant_mean_inside (xs : List ℂ)
    (hu : ∀ z ∈ xs, ‖z‖ ≤ 1) (hd : ∃ z ∈ xs, z ≠ mean xs) :
    ‖mean xs‖ < 1 := by
  obtain ⟨z,hz,hne⟩ := hd
  have hp := variance_positive_of_mem_ne hz hne
  rw [variance_at_mean] at hp
  have he := energy_le_length xs hu
  by_contra! hm
  have hs : 1 ≤ Complex.normSq (mean xs) := Complex.one_le_normSq_iff.mpr hm
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (xs.length:ℝ) by exact Nat.cast_nonneg _)
  linarith

theorem norm_mul_lt_pos_bound {m z : ℂ} {B : ℝ}
    (hm : ‖m‖ < 1) (hB : 0 < B) (hz : ‖z‖ ≤ B) : ‖m*z‖ < B := by
  rw [Complex.norm_mul]
  calc
    _ ≤ ‖m‖*B := mul_le_mul_of_nonneg_left hz (norm_nonneg m)
    _ < 1*B := mul_lt_mul_of_pos_right hm hB
    _ = B := one_mul _

theorem block_bound_strict (k : ℕ) (a m : ℂ) (hk : 2 ≤ k)
    (ha : ‖a‖ ≤ 1) (hm : ‖m‖ < 1) (hne : a ≠ m) :
    ‖a^k * residual k a m - m^(k+1)‖ <
      ((k:ℝ)*((k+1:ℕ):ℝ)/2)*Complex.normSq (a-m) := by
  cases k with
  | zero => omega
  | succ l =>
    have hl : 0 < l := by omega
    have hprev := block_bound l a m ha hm.le
    let B := ((l:ℝ)*((l+1:ℕ):ℝ)/2)*Complex.normSq (a-m)
    have hB : 0 < B := by
      have h1 : 0 < (l:ℝ) := by exact_mod_cast hl
      have h2 : 0 < ((l+1:ℕ):ℝ) := by exact_mod_cast (show 0 < l+1 by omega)
      exact mul_pos (div_pos (mul_pos h1 h2) (by norm_num)) (normSq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hstrict : ‖m*(a^l * residual l a m - m^(l+1))‖ < B :=
      norm_mul_lt_pos_bound hm hB hprev
    have he :
        a^(l+1) * residual (l+1) a m - m^((l+1)+1) =
          (a^(l+1) * residual (l+1) a m - m*(a^l * residual l a m)) +
            m*(a^l * residual l a m - m^(l+1)) := by
      rw [pow_succ' m (l+1)]
      ring
    rw [he]
    calc
      _ ≤ ‖a^(l+1) * residual (l+1) a m - m*(a^l * residual l a m)‖ +
          ‖m*(a^l * residual l a m - m^(l+1))‖ := norm_add_le _ _
      _ < ((l+1:ℕ):ℝ)*Complex.normSq (a-m) + B :=
        add_lt_add_of_le_of_lt (block_step_norm l a m ha) hstrict
      _ = _ := by
        dsimp [B]
        simp only [Nat.cast_succ,Nat.cast_add,Nat.cast_one]
        ring

theorem block_energy_strict (k : ℕ) (a m : ℂ) (hk : 2 ≤ k)
    (ha : ‖a‖ ≤ 1) (hm : ‖m‖ < 1) (hne : a ≠ m) :
    ‖a^k * residual k a m - m^(k+1)‖ <
      ((k:ℝ)*Complex.normSq a + Complex.normSq (residual k a m) -
        ((k+1:ℕ):ℝ)*Complex.normSq m)/2 := by
  calc
    _ < ((k:ℝ)*((k+1:ℕ):ℝ)/2)*Complex.normSq (a-m) :=
      block_bound_strict k a m hk ha hm hne
    _ = _ := by rw [block_energy_identity]; ring

end OPGComplexProduct
