/- Finite list induction, energy telescope, exact centered variance. Static candidate. -/
import OPGComplexProductBlock
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp

namespace OPGComplexProduct

noncomputable def mean (xs : List ℂ) : ℂ := xs.sum / (xs.length : ℂ)

noncomputable def energy (xs : List ℂ) : ℝ :=
  (xs.map Complex.normSq).sum

noncomputable def variance (xs : List ℂ) (m : ℂ) : ℝ :=
  (xs.map (fun z => Complex.normSq (z-m))).sum

theorem energy_cons (x : ℂ) (xs : List ℂ) :
    energy (x::xs) = Complex.normSq x + energy xs := rfl

theorem sum_norm_le_length (xs : List ℂ) (h : ∀ x ∈ xs, ‖x‖ ≤ 1) :
    ‖xs.sum‖ ≤ (xs.length : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    calc
      ‖(x::xs).sum‖ ≤ ‖x‖ + ‖xs.sum‖ := norm_add_le _ _
      _ ≤ 1 + (xs.length : ℝ) := add_le_add hx ht
      _ = ((x::xs).length : ℝ) := by
        simp only [List.length_cons, Nat.cast_succ]; ring

theorem sum_eq_length_mean (xs : List ℂ) :
    xs.sum = (xs.length : ℂ) * mean xs := by
  cases xs with
  | nil => simp [mean]
  | cons x xs =>
    have hn : ((x::xs).length : ℂ) ≠ 0 := by
      exact_mod_cast (show (x::xs).length ≠ 0 by simp)
    unfold mean
    field_simp [hn] <;> ring

theorem mean_norm_le_one (xs : List ℂ) (h : ∀ x ∈ xs, ‖x‖ ≤ 1) :
    ‖mean xs‖ ≤ 1 := by
  cases xs with
  | nil => simp [mean]
  | cons x xs =>
    have H := sum_norm_le_length (x::xs) h
    rw [sum_eq_length_mean (x::xs), Complex.norm_mul, Complex.norm_natCast] at H
    have hn : 0 < ((x::xs).length : ℝ) := by
      exact_mod_cast (show 0 < (x::xs).length by simp)
    exact (mul_le_iff_le_one_right hn).mp H

theorem energy_bound (xs : List ℂ) (m : ℂ)
    (hunit : ∀ x ∈ xs, ‖x‖ ≤ 1)
    (hm : ‖m‖ ≤ 1) (hsum : xs.sum = (xs.length : ℂ)*m) :
    ‖xs.prod - m^xs.length‖ ≤
      (energy xs - (xs.length : ℝ)*Complex.normSq m)/2 := by
  induction xs generalizing m with
  | nil => simp [energy]
  | cons x xs ih =>
    have hx := hunit x (by simp)
    have ht : ∀ z ∈ xs, ‖z‖ ≤ 1 := fun z hz => hunit z (by simp [hz])
    let a := mean xs
    have ha : ‖a‖ ≤ 1 := mean_norm_le_one xs ht
    have hA : xs.sum = (xs.length : ℂ)*a := sum_eq_length_mean xs
    have htail := ih a ht ha hA
    have hx_res : x = residual xs.length a m := by
      have hs : x + (xs.length : ℂ)*a = ((xs.length : ℂ)+1)*m := by
        simpa only [List.sum_cons, List.length_cons, Nat.cast_succ, hA] using hsum
      calc
        x = ((xs.length : ℂ)+1)*m - (xs.length : ℂ)*a := eq_sub_of_add_eq hs
        _ = residual xs.length a m := by unfold residual; ring
    have hb := block_energy xs.length a m ha hm
    rw [← hx_res] at hb
    rw [List.prod_cons, List.length_cons, energy_cons]
    have e : x*xs.prod - m^(xs.length+1) =
          x*(xs.prod-a^xs.length) + (a^xs.length*x - m^(xs.length+1)) := by ring
    rw [e]
    calc
      _ ≤ ‖x*(xs.prod-a^xs.length)‖ + ‖a^xs.length*x - m^(xs.length+1)‖ :=
        norm_add_le _ _
      _ ≤ (energy xs - (xs.length : ℝ)*Complex.normSq a)/2 +
          ((xs.length : ℝ)*Complex.normSq a + Complex.normSq x -
            ((xs.length+1 : ℕ) : ℝ)*Complex.normSq m)/2 :=
        add_le_add ((norm_mul_le_right hx _).trans htail) hb
      _ = _ := by ring

theorem variance_expand (xs : List ℂ) (m : ℂ) :
    variance xs m = energy xs -
      2*(xs.sum.re*m.re + xs.sum.im*m.im) + (xs.length : ℝ)*Complex.normSq m := by
  induction xs with
  | nil => simp [variance, energy]
  | cons x xs ih =>
    change Complex.normSq (x-m) + variance xs m =
      Complex.normSq x + energy xs -
      2*((x+xs.sum).re*m.re + (x+xs.sum).im*m.im) +
        ((xs.length+1 : ℕ) : ℝ)*Complex.normSq m
    rw [ih]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Nat.cast_add, Nat.cast_one]
    ring

theorem variance_at_mean (xs : List ℂ) :
    variance xs (mean xs) =
      energy xs - (xs.length : ℝ)*Complex.normSq (mean xs) := by
  set m := mean xs
  have H : xs.sum=(xs.length : ℂ)*m := sum_eq_length_mean xs
  rw [variance_expand, H]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im]
  ring

theorem list_half_bound (xs : List ℂ) (h : ∀ z ∈ xs, ‖z‖ ≤ 1) :
    ‖xs.prod - (mean xs)^xs.length‖ ≤ variance xs (mean xs)/2 := by
  rw [variance_at_mean]
  exact energy_bound xs (mean xs) h (mean_norm_le_one xs h) (sum_eq_length_mean xs)

end OPGComplexProduct
