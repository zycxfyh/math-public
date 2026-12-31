import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card

/-! The finite incidence counting step of the specialized attachment
lollipop argument. It does not construct path states or rotation options. -/

namespace FCSTParity
open Finset

universe u v
variable {A : Type u}

theorem paired_card_even (s : Finset A) (f : A → A)
    (closed : ∀ x ∈ s, f x ∈ s)
    (inv : ∀ x ∈ s, f (f x) = x)
    (free : ∀ x ∈ s, f x ≠ x) : s.card % 2 = 0 := by
  classical
  refine Finset.strongInductionOn
    (p := fun t => (∀ x ∈ t, f x ∈ t) →
      (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) →
      t.card % 2 = 0) s ?_ closed inv free
  intro t ih hc hi hn
  by_cases ht : t = ∅
  · simp [ht]
  rcases Finset.nonempty_iff_ne_empty.mpr ht with ⟨a, ha⟩
  let b := f a
  have hb : b ∈ t := hc a ha
  have hba : b ≠ a := hn a ha
  have hb' : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
  let r := (t.erase a).erase b
  have hrlt : r ⊂ t := lt_of_le_of_lt
    (Finset.erase_subset b (t.erase a)) (Finset.erase_ssubset ha)
  have hrsub : r ⊆ t := (Finset.erase_subset b (t.erase a)).trans
    (Finset.erase_subset a t)
  have hrclosed : ∀ x ∈ r, f x ∈ r := by
    intro x hx
    have hx0 : x ≠ b ∧ x ∈ t.erase a := Finset.mem_erase.mp hx
    have hx1 : x ≠ a ∧ x ∈ t := Finset.mem_erase.mp hx0.2
    refine Finset.mem_erase.mpr ⟨?_,
      Finset.mem_erase.mpr ⟨?_, hc x hx1.2⟩⟩
    · intro h
      have h' := congrArg f h
      have hfa : f b = a := hi a ha
      rw [hi x hx1.2, hfa] at h'
      exact hx1.1 h'
    · intro h
      have h' := congrArg f h
      rw [hi x hx1.2] at h'
      exact hx0.1 h'
  have heven := ih r hrlt hrclosed (fun x hx => hi x (hrsub hx))
    (fun x hx => hn x (hrsub hx))
  have h1 := Finset.card_erase_add_one ha
  have h2 : r.card + 1 = (t.erase a).card := Finset.card_erase_add_one hb'
  omega

theorem even_options {S : Type u} {Choice : S → Type v}
    (states : Finset S) (choices : ∀ p, Finset (Choice p))
    (he : ∀ p ∈ states, (choices p).card % 2 = 0) :
    (states.sigma choices).card % 2 = 0 := by
  classical
  rw [Finset.card_sigma]
  induction states using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha0 := he a (Finset.mem_insert_self a s)
    have hs0 := ih (fun x hx => he x (Finset.mem_insert_of_mem hx))
    omega

theorem exists_other_closing (options : Finset A) (closing : A → Prop)
    [DecidablePred closing] (he : options.card % 2 = 0)
    (rotate : A → A)
    (hr : ∀ x ∈ options.filter (fun y => ¬ closing y),
      rotate x ∈ options.filter (fun y => ¬ closing y))
    (hi : ∀ x ∈ options.filter (fun y => ¬ closing y),
      rotate (rotate x) = x)
    (hf : ∀ x ∈ options.filter (fun y => ¬ closing y), rotate x ≠ x)
    (old : A) (hold : old ∈ options.filter closing) :
    ∃ other ∈ options.filter closing, other ≠ old := by
  classical
  have hr0 := paired_card_even (options.filter (fun x => ¬ closing x)) rotate hr hi hf
  have hsplit := Finset.card_filter_add_card_filter_not (s := options) closing
  have hc0 : (options.filter closing).card % 2 = 0 := by omega
  have hpos : 0 < (options.filter closing).card :=
    Finset.card_pos.mpr ⟨old, hold⟩
  have herase := Finset.card_erase_add_one hold
  have hpos' : 0 < ((options.filter closing).erase old).card := by omega
  rcases Finset.card_pos.mp hpos' with ⟨other, hother⟩
  exact ⟨other, (Finset.mem_erase.mp hother).2, (Finset.mem_erase.mp hother).1⟩

end FCSTParity
