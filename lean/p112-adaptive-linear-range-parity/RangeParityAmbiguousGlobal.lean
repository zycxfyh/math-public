-- UNCOMPILED. Aggregation lemma; no probability library required.
import Mathlib.Data.Finset.Card

namespace RangeParityLinear
theorem global_ambiguous_bound {V : Type*} [Fintype V]
    (amb good : V → Prop) [DecidablePred amb] [DecidablePred good]
    (e : V ≃ V) (hkeep : ∀ x, amb (e x) ↔ amb x)
    (hflip : ∀ x, amb x → (good (e x) ↔ ¬ good x)) :
    (Finset.univ.filter amb).card ≤
      2 * (Finset.univ.filter (fun x => ¬ good x)).card := by
  let s := Finset.univ.filter amb
  have hpair : (s.filter good).card = (s.filter (fun x => ¬ good x)).card := by
    apply Finset.card_equiv e
    intro x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hkeep]
    by_cases ha : amb x
    · rw [hflip x ha]
      simp [ha]
    · simp [ha]
  have hsum := Finset.card_filter_add_card_filter_not (s := s) good
  have hle : (s.filter (fun x => ¬ good x)).card ≤
      (Finset.univ.filter (fun x => ¬ good x)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hx).2
  change s.card ≤ _
  omega
end RangeParityLinear
