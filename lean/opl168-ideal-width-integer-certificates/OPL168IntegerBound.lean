/- UNCOMPILED, conditional OPL168 Cramer bound. The determinant argument is the
one-column variant of Mathlib.LinearAlgebra.Matrix.AbsoluteValue.det_le
(Anne Baanen, Apache-2.0), using its existing Leibniz identity and products. -/
import OPL168IntegerScale
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace OPL168
open Matrix Finset
open scoped BigOperators

-- One bounded column contributes 1 instead of C in each permutation product.
theorem det_one_small_column {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (C : ℤ)
    (hC : 0 ≤ C) (hj : ∀ i, |A i j| ≤ 1)
    (hA : ∀ i k, k ≠ j → |A i k| ≤ C) :
    |A.det| ≤ (n.factorial : ℤ) * C^(n-1) := by
  classical
  let abv : AbsoluteValue ℤ ℤ := AbsoluteValue.abs
  change abv A.det ≤ _
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
      abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (A (σ i) i) :=
      sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), C^(n-1) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← Finset.prod_erase_mul Finset.univ (fun i => abv (A (σ i) i))
        (Finset.mem_univ j)]
      have hprod :
          (∏ i ∈ (Finset.univ : Finset (Fin n)).erase j, abv (A (σ i) i)) ≤ C^(n-1) := by
        calc
          _ ≤ ∏ _i ∈ (Finset.univ : Finset (Fin n)).erase j, C :=
            Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i hi =>
              hA (σ i) i (Finset.mem_erase.mp hi).1)
          _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      calc
        _ ≤ C^(n-1) * (1:ℤ) :=
          mul_le_mul hprod (hj (σ j)) (abv.nonneg _) (pow_nonneg hC _)
        _ = _ := mul_one _
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

theorem cramer_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (C : ℤ) (hC : 0 ≤ C)
    (hA : ∀ i k, |A i k| ≤ C) (hb : ∀ i, |b i| ≤ 1) (j : Fin n) :
    |A.cramer b j| ≤ (n.factorial : ℤ) * C^(n-1) := by
  rw [Matrix.cramer_apply]
  apply det_one_small_column _ j C hC
  · intro i
    simpa only [Matrix.updateCol_self] using hb i
  · intro i k hk
    rw [Matrix.updateCol_ne hk]
    exact hA i k

-- Consumes the actual previous integer-scale theorem, not a new solver or
-- an assertion that a full-rank active system exists.
theorem bounded_integer_scale {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (y : Fin n → ℚ)
    (C : ℤ) (hC : 0 ≤ C)
    (hA : ∀ i k, |A i k| ≤ C) (hb : ∀ i, |b i| ≤ 1)
    (hdet : A.det ≠ 0) (hy : ∀ i, 0 ≤ y i)
    (h : (A.map fun a : ℤ => (a : ℚ)) *ᵥ y = fun i => (b i : ℚ)) :
    ∃ z : Fin n → ℤ,
      (∀ i, 0 ≤ z i ∧ z i ≤ (n.factorial : ℤ) * C^(n-1)) ∧
      (∀ i, (z i : ℚ) = |(A.det : ℚ)| * y i) ∧
      (∀ f : (Fin n → ℚ) →ₗ[ℚ] ℚ,
        (0 < f (fun i => (z i : ℚ)) ↔ 0 < f y) ∧
        (f (fun i => (z i : ℚ)) = 0 ↔ f y = 0) ∧
        (f (fun i => (z i : ℚ)) < 0 ↔ f y < 0)) := by
  obtain ⟨z,hz0,hz,hsign⟩ := integer_scale_certificate A b y hdet hy h
  refine ⟨z,fun i => ⟨hz0 i,?_⟩,hz,hsign⟩
  have hc : (A.cramer b i : ℚ) = (A.det : ℚ) * y i := by
    rw [Matrix.cramer_eq_adjugate_mulVec]
    exact adjugate_integral_scale A b y h i
  have habs : |(z i : ℚ)| = |(A.cramer b i : ℚ)| := by
    rw [hz i,hc,abs_mul,abs_mul,abs_abs]
  have habs' : |z i| = |A.cramer b i| := by exact_mod_cast habs
  rw [← abs_of_nonneg (hz0 i),habs']
  exact cramer_bound A b C hC hA hb i

end OPL168
