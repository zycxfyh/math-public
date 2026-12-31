/- Uncompiled OPL168 conditional integer certificate, not NP membership. -/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

namespace OPL168
open Matrix

-- Reuses integral adjugate; no new linear solver.
theorem adjugate_integral_scale {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (y : Fin n → ℚ)
    (h : (A.map fun a : ℤ => (a : ℚ)) *ᵥ y = fun i => (b i : ℚ)) :
    ∀ i, ((A.adjugate *ᵥ b) i : ℚ) = (A.det : ℚ) * y i := by
  let r : ℤ →+* ℚ := Int.castRingHom ℚ
  have hm : r.mapMatrix A.adjugate = (r.mapMatrix A).adjugate :=
    r.map_adjugate A
  have hd : (A.det : ℚ) = (r.mapMatrix A).det := r.map_det A
  have he : (r.mapMatrix A) *ᵥ y = r ∘ b := h
  intro i
  change r ((A.adjugate *ᵥ b) i) = _
  rw [r.map_mulVec]
  change ((r.mapMatrix A.adjugate) *ᵥ (r ∘ b)) i = _
  rw [hm, ← he, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, ← hd] <;> rfl

theorem integer_scale {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (y : Fin n → ℚ)
    (h : (A.map fun a : ℤ => (a : ℚ)) *ᵥ y = fun i => (b i : ℚ)) :
    ∃ z : Fin n → ℤ, ∀ i, (z i : ℚ) = |(A.det : ℚ)| * y i := by
  have hs := adjugate_integral_scale A b y h
  by_cases hp : 0 ≤ (A.det : ℚ)
  · exact ⟨A.adjugate *ᵥ b, fun i => by rw [abs_of_nonneg hp]; exact hs i⟩
  · refine ⟨fun i => -((A.adjugate *ᵥ b) i), fun i => ?_⟩
    rw [Int.cast_neg, hs i, abs_of_neg (lt_of_not_ge hp), neg_mul]

theorem integer_scale_certificate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ) (y : Fin n → ℚ)
    (hdet : A.det ≠ 0) (hy : ∀ i, 0 ≤ y i)
    (h : (A.map fun a : ℤ => (a : ℚ)) *ᵥ y = fun i => (b i : ℚ)) :
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i) ∧
      (∀ i, (z i : ℚ) = |(A.det : ℚ)| * y i) ∧
      (∀ f : (Fin n → ℚ) →ₗ[ℚ] ℚ,
        (0 < f (fun i => (z i : ℚ)) ↔ 0 < f y) ∧
        (f (fun i => (z i : ℚ)) = 0 ↔ f y = 0) ∧
        (f (fun i => (z i : ℚ)) < 0 ↔ f y < 0)) := by
  obtain ⟨z,hz⟩ := integer_scale A b y h
  have hd : (A.det : ℚ) ≠ 0 := by exact_mod_cast hdet
  have hp : 0 < |(A.det : ℚ)| := abs_pos.mpr hd
  refine ⟨z, fun i => ?_, hz, fun f => ?_⟩
  · have hzi : 0 ≤ (z i : ℚ) := by rw [hz]; exact mul_nonneg hp.le (hy i)
    exact_mod_cast hzi
  · have hfun : (fun i => (z i : ℚ)) = |(A.det : ℚ)| • y := funext hz
    rw [hfun, map_smul]
    change (0 < |(A.det : ℚ)| * f y ↔ 0 < f y) ∧
      (|(A.det : ℚ)| * f y = 0 ↔ f y = 0) ∧
      (|(A.det : ℚ)| * f y < 0 ↔ f y < 0)
    refine ⟨mul_pos_iff_of_pos_left hp,
      by simp [ne_of_gt hp], ?_⟩
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hp.le (le_of_not_gt hn))) h
    · exact mul_neg_of_pos_of_neg hp

-- Fixed-x triangle oriented area: exact rational scaling, no fixed-height premise.
def orient (x y : ℚ × ℚ) (z : ℚ × ℚ) : ℚ :=
  (y.1-x.1)*(z.2-x.2) - (z.1-x.1)*(y.2-x.2)

theorem orient_scale (c : ℚ) (p q r : ℚ × ℚ) :
    orient (p.1,c*p.2) (q.1,c*q.2) (r.1,c*r.2) = c*orient p q r := by
  simp only [orient]
  ring

end OPL168
