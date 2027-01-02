import Q810CounterexampleBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Q810.Counterexample
open Finset
open scoped BigOperators

theorem child_card_le_two (a : Arc) : (children a).card ≤ 2 := by
  have hall : ∀ b : Arc, (children b).card ≤ 2 := by decide
  exact hall a

theorem child_first_injective (a : Arc) :
    Set.InjOn (fun b : Arc => b.val.1) ↑(children a) := by
  intro b hb c hc h
  have h₁ : b.val.2 = a.val.1 := (Finset.mem_filter.mp hb).2.1
  have h₂ : c.val.2 = a.val.1 := (Finset.mem_filter.mp hc).2.1
  apply Subtype.ext
  exact Prod.ext h (h₁.trans h₂.symm)

theorem twiceA_bounds (a : Arc) : 52 ≤ twiceA a ∧ twiceA a ≤ 102 := by
  have hall : ∀ b : Arc, 52 ≤ twiceA b ∧ twiceA b ≤ 102 := by decide
  exact hall a

theorem twiceA_recurrence (a : Arc) :
    2 * twiceA a = 4 + ∑ b ∈ children a, twiceA b := by
  have hall : ∀ c : Arc, 2 * twiceA c = 4 + ∑ b ∈ children c, twiceA b := by decide
  exact hall a

theorem A_bounds (a : Arc) : 26 ≤ cavityA a ∧ cavityA a ≤ 51 := by
  have h₁ : (52 : ℚ) ≤ (twiceA a : ℚ) := by exact_mod_cast (twiceA_bounds a).1
  have h₂ : (twiceA a : ℚ) ≤ 102 := by exact_mod_cast (twiceA_bounds a).2
  unfold cavityA
  constructor <;> linarith

theorem A_recurrence (a : Arc) :
    cavityA a = 1 + (1/2 : ℚ) * (∑ b ∈ children a, cavityA b) := by
  have he : (2 : ℚ) * (twiceA a : ℚ) =
      4 + ∑ b ∈ children a, (twiceA b : ℚ) := by
    exact_mod_cast twiceA_recurrence a
  simp only [cavityA, ← Finset.sum_div]
  linarith

theorem A_root16 : rootTreeMean 16 = 51 := by
  have hn : ((Finset.univ : Finset Arc).filter
      (fun a => a.val.2 = 16)).sum twiceA = 200 := by decide
  have hq : (∑ a ∈ (Finset.univ : Finset Arc).filter (fun a => a.val.2 = 16),
      (twiceA a : ℚ)) = 200 := by exact_mod_cast hn
  change 1 + (1/2 : ℚ) * ((Finset.univ : Finset Arc).filter
    (fun a => a.val.2 = 16)).sum (fun a => (twiceA a : ℚ)/2) = 51
  rw [← Finset.sum_div,hq]
  norm_num

theorem base_table : BaseTableGoal := by
  refine ⟨by decide,by decide,?_,A_root16⟩
  intro a
  exact ⟨(A_bounds a).1,(A_bounds a).2,child_card_le_two a,A_recurrence a⟩

end Q810.Counterexample
