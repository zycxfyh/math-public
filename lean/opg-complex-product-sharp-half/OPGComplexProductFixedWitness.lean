/- Fixed-length witnesses for the already verified sharp product inequality.
Static candidate; imports the accepted original, not another proof of it. -/
import OPGComplexProductOriginal

open scoped BigOperators
namespace OPGComplexProduct

noncomputable def fixedWitness (k : ℕ) (e : ℝ) : Fin (k+2) → ℂ :=
  Fin.cons 1 (Fin.cons ((1-2*e : ℝ) : ℂ) (fun _ : Fin k => ((1-e : ℝ) : ℂ)))

theorem fixedWitness_unit (k : ℕ) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ (1/2 : ℝ)) :
    ∀ i, ‖fixedWitness k e i‖ ≤ 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fixedWitness,complex_norm_one]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [fixedWitness,Fin.cons_succ,Fin.cons_zero]
      rw [Complex.norm_of_nonneg (show 0 ≤ 1-2*e by linarith)]
      linarith
    · simp only [fixedWitness,Fin.cons_succ]
      rw [Complex.norm_of_nonneg (show 0 ≤ 1-e by linarith)]
      linarith

theorem fixedWitness_mean (k : ℕ) (e : ℝ) :
    finMean (fixedWitness k e) = ((1-e : ℝ) : ℂ) := by
  have hn : ((k+2 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show k+2 ≠ 0 by omega)
  unfold finMean
  apply (div_eq_iff hn).mpr
  simp [fixedWitness,Fin.sum_cons,Finset.sum_const,nsmul_eq_mul,Nat.cast_add] <;> push_cast <;> ring

theorem fixedWitness_product (k : ℕ) (e : ℝ) :
    (∏ i, fixedWitness k e i) = (( (1-2*e) * (1-e)^k : ℝ) : ℂ) := by
  simp [fixedWitness,Fin.prod_cons,Fin.prod_const] <;> push_cast <;> ring

theorem fixedWitness_error (k : ℕ) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ (1/2 : ℝ)) :
    ‖(∏ i, fixedWitness k e i) - (finMean (fixedWitness k e))^(k+2)‖ = e^2*(1-e)^k := by
  rw [fixedWitness_product,fixedWitness_mean]
  have h : (((1-2*e)*(1-e)^k : ℝ):ℂ) - (((1-e : ℝ):ℂ))^(k+2) =
      -((e^2*(1-e)^k : ℝ):ℂ) := by
    push_cast
    rw [show k+2 = Nat.succ (Nat.succ k) by omega]
    simp only [pow_succ]
    ring
  rw [h,norm_neg,Complex.norm_of_nonneg
    (mul_nonneg (sq_nonneg e) (pow_nonneg (by linarith : 0 ≤ 1-e) k))]

theorem fixedWitness_variance (k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∑ i, ‖fixedWitness k e i-finMean (fixedWitness k e)‖^2) = 2*e^2 := by
  rw [fixedWitness_mean,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h1 : (1:ℂ)-((1-e : ℝ):ℂ) = (e:ℂ) := by push_cast; ring
  have h2 : ((1-2*e:ℝ):ℂ)-((1-e:ℝ):ℂ) = -(e:ℂ) := by push_cast; ring
  simp [fixedWitness,h1,h2,norm_neg,Complex.norm_of_nonneg he]
  have h3 : (e:ℂ)-2*(e:ℂ) = -(e:ℂ) := by ring
  rw [h3,norm_neg,Complex.norm_of_nonneg he]
  ring

end OPGComplexProduct
