/- Literal original finite tuple and sharp constant. Static candidate. -/
import OPGComplexProductList
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

open scoped BigOperators

namespace OPGComplexProduct

noncomputable def finMean {n : ℕ} (z : Fin n → ℂ) : ℂ :=
  (∑ i, z i) / (n : ℂ)

theorem fin_half_bound {n : ℕ} (z : Fin n → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) :
    ‖(∏ i, z i) - (finMean z)^n‖ ≤ (∑ i, ‖z i - finMean z‖^2)/2 := by
  have H := list_half_bound (List.ofFn z) (List.forall_mem_ofFn_iff.mpr h)
  simpa only [mean, variance, finMean, Fin.prod_ofFn, Fin.sum_ofFn, List.length_ofFn,
    List.map_ofFn, Function.comp_apply, Complex.normSq_eq_norm_sq] using H

def Universal (c : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ‖(∏ i, z i) - (finMean z)^n‖ ≤ c*(∑ i, ‖z i - finMean z‖^2)

theorem half_works : Universal (1/2) := by
  intro n _ z h
  have H := fin_half_bound z h
  linarith only [H]

noncomputable def witness : Fin 2 → ℂ := fun i => if i=0 then 1 else -1

theorem witness_unit : ∀ i, ‖witness i‖ ≤ 1 := by
  have hneg : ‖(-1 : ℂ)‖=1 := by rw [norm_neg, complex_norm_one]
  intro i
  by_cases hi : i=0 <;> simp [witness, hi, complex_norm_one, hneg]

theorem witness_zero : finMean witness=0 := by
  simp [finMean, Fin.sum_univ_two, witness]

theorem witness_error : ‖(∏ i, witness i) - (finMean witness)^2‖=1 := by
  have hneg : ‖(-1 : ℂ)‖=1 := by rw [norm_neg, complex_norm_one]
  simp [witness_zero, Fin.prod_univ_two, witness, hneg]

theorem witness_variance : (∑ i, ‖witness i-finMean witness‖^2)=2 := by
  have hneg : ‖(-1 : ℂ)‖=1 := by rw [norm_neg, complex_norm_one]
  norm_num [witness_zero, Fin.sum_univ_two, witness, complex_norm_one, hneg]

theorem half_best (c : ℝ) (H : Universal c) : (1/2 : ℝ) ≤ c := by
  have h := H 2 (by decide) witness witness_unit
  rw [witness_error, witness_variance] at h
  linarith only [h]

theorem smaller_constant_fails : ¬ Universal (1/3) := by
  intro H
  have h := half_best (1/3) H
  norm_num at h

theorem original_positive_answer : ∃ c : ℝ, 0<c ∧ Universal c :=
  ⟨1/2, by norm_num, half_works⟩

theorem exact_sharp_constant : Universal (1/2) ∧
    ∀ c : ℝ, Universal c → (1/2 : ℝ) ≤ c :=
  ⟨half_works, half_best⟩

#print axioms block_step
#print axioms block_energy_identity
#print axioms block_bound
#print axioms block_energy
#print axioms energy_bound
#print axioms variance_expand
#print axioms variance_at_mean
#print axioms list_half_bound
#print axioms fin_half_bound
#print axioms half_works
#print axioms witness_unit
#print axioms witness_error
#print axioms witness_variance
#print axioms half_best
#print axioms smaller_constant_fails
#print axioms original_positive_answer
#print axioms exact_sharp_constant

end OPGComplexProduct
