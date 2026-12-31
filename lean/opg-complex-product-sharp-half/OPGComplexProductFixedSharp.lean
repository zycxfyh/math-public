/- Every fixed length >=2 has optimal constant exactly 1/2. No limiting argument. -/
import OPGComplexProductFixedWitness

open scoped BigOperators
namespace OPGComplexProduct

def FixedConstant (n : ℕ) (c : ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ‖(∏ i, z i) - (finMean z)^n‖ ≤ c*(∑ i, ‖z i-finMean z‖^2)

theorem bernoulli_decrease (k : ℕ) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    1-(k:ℝ)*e ≤ (1-e)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he')
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have hq : 0 ≤ (k:ℝ)*e^2 := mul_nonneg hk (sq_nonneg e)
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [hh,hq]

theorem fixed_counterexample (k : ℕ) (c : ℝ) (hc : c < (1/2 : ℝ)) :
    ∃ z : Fin (k+2) → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧
      c*(∑ i, ‖z i-finMean z‖^2) < ‖(∏ i, z i)-(finMean z)^(k+2)‖ := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hd : 0 < 2*((k:ℝ)+1) := by linarith
  let e := min (1/4:ℝ) ((1-2*c)/(2*((k:ℝ)+1)))
  have he : 0 < e := lt_min (by norm_num) (div_pos (by linarith) hd)
  have he' : e ≤ (1/2:ℝ) := (min_le_left _ _).trans (by norm_num)
  have hsmall : e ≤ (1-2*c)/(2*((k:ℝ)+1)) := min_le_right _ _
  have hmul := (le_div_iff₀ hd).mp hsmall
  have hke : 0 ≤ (k:ℝ)*e := mul_nonneg hk he.le
  have hstrict : 2*c < 1-(k:ℝ)*e := by nlinarith only [hmul,hke,he]
  have hp : 2*c < (1-e)^k := hstrict.trans_le (bernoulli_decrease k e he.le (by linarith))
  refine ⟨fixedWitness k e,fixedWitness_unit k e he.le he',?_⟩
  rw [fixedWitness_variance k e he.le,fixedWitness_error k e he.le he']
  calc
    c*(2*e^2) = e^2*(2*c) := by ring
    _ < e^2*(1-e)^k := mul_lt_mul_of_pos_left hp (pow_pos he 2)

theorem fixed_sharp (k : ℕ) : FixedConstant (k+2) (1/2) ∧
    ∀ c : ℝ, FixedConstant (k+2) c → (1/2 : ℝ) ≤ c := by
  refine ⟨half_works (k+2) (by omega),?_⟩
  intro c H
  by_contra h
  obtain ⟨z,hz,hcontra⟩ := fixed_counterexample k c (lt_of_not_ge h)
  exact (not_lt_of_ge (H z hz)) hcontra

theorem fixed_one_all (c : ℝ) : FixedConstant 1 c := by
  intro z _
  have hm : finMean z = z 0 := by simp [finMean,Fin.sum_univ_one]
  rw [hm]
  simp [Fin.prod_univ_one,Fin.sum_univ_one]

theorem two_equality (z : Fin 2 → ℂ) :
    ‖(∏ i, z i)-(finMean z)^2‖ = (∑ i, ‖z i-finMean z‖^2)/2 := by
  have hm : finMean z = (z 0+z 1)/2 := by norm_num [finMean,Fin.sum_univ_two]
  rw [hm,Fin.prod_univ_two,Fin.sum_univ_two]
  have hprod : z 0*z 1-((z 0+z 1)/2)^2 = -((z 0-z 1)/2)^2 := by ring
  have h0 : z 0-(z 0+z 1)/2 = (z 0-z 1)/2 := by ring
  have h1 : z 1-(z 0+z 1)/2 = -((z 0-z 1)/2) := by ring
  rw [hprod,h0,h1]
  simp only [norm_neg,Complex.norm_pow]
  ring

end OPGComplexProduct
