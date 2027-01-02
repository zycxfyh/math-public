import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! UNCOMPILED. Finite distinct-point moments; a native finite-sum
Vandermonde substitute avoiding determinants and infinite power series. -/
namespace RankFiveHalfRoot
open scoped BigOperators
variable {K I : Type*} [Field K] [DecidableEq I]

/-- The first card(s) moments force coefficients at distinct points to vanish.
Drop one point using the difference of consecutive moments. -/
theorem distinct_moments_zero (s : Finset I) (x : I→K)
    (hx : Set.InjOn x (↑s : Set I)) (c : I→K)
    (hm : ∀ n<s.card, (∑ i∈s, c i * (x i)^n)=0) :
    ∀ i∈s,c i=0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have hcard : (insert a s).card=s.card+1 := Finset.card_insert_of_notMem ha
    have hxs : Set.InjOn x (↑s : Set I) := by
      intro i hi j hj hij
      exact hx (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    let d (i : I) := c i * (x i-x a)
    have hd : ∀ n<s.card,(∑ i∈s,d i*(x i)^n)=0 := by
      intro n hn
      have h₀ := hm n (by omega)
      have h₁ := hm (n+1) (by omega)
      rw [Finset.sum_insert ha] at h₀ h₁
      calc
        _ = (∑ i∈s,c i*(x i)^(n+1)) - x a*(∑ i∈s,c i*(x i)^n) := by
          rw [Finset.mul_sum,←Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [d]
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [pow_succ] at h₁
          linear_combination h₁ - x a * h₀
    have hdz := ih hxs d hd
    have hcz (i : I) (hi : i∈s) : c i=0 := by
      have hne : x i≠x a := by
        intro h
        have e := hx (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self _ _) h
        exact ha (e ▸ hi)
      exact (mul_eq_zero.mp (hdz i hi)).resolve_right (sub_ne_zero.mpr hne)
    have h₀ := hm 0 (by omega)
    rw [Finset.sum_insert ha] at h₀
    have hsz : (∑ i∈s,c i*(x i)^0)=0 := by
      exact Finset.sum_eq_zero (fun i hi=>by rw [hcz i hi,zero_mul])
    rw [hsz,add_zero,pow_zero,mul_one] at h₀
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact h₀
    · exact hcz i hi

/-- Nonzero distinct points permit a consecutive window of moments starting
at any exponent. This is the exact finite substitute for the paper poles. -/
theorem distinct_shifted_moments_zero (s : Finset I) (x : I→K)
    (hx : Set.InjOn x (↑s : Set I)) (hne : ∀ i∈s,x i≠0)
    (c : I→K) (k : ℕ)
    (hm : ∀ n<s.card, (∑ i∈s,c i*(x i)^(k+n))=0) :
    ∀ i∈s,c i=0 := by
  let d (i : I) := c i*(x i)^k
  have hd : ∀ n<s.card,(∑ i∈s,d i*(x i)^n)=0 := by
    intro n hn
    simpa only [d,pow_add,mul_assoc] using hm n hn
  have h := distinct_moments_zero s x hx d hd
  intro i hi
  exact (mul_eq_zero.mp (h i hi)).resolve_right (pow_ne_zero _ (hne i hi))

-- #print axioms distinct_moments_zero
-- #print axioms distinct_shifted_moments_zero
end RankFiveHalfRoot
