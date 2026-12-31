import FCSuffixPrefixTwoOriginal
import Mathlib.Tactic.NormNum

open FCSuffixPrefixTwo
open Finset

-- q=2, a=1, b=2 attainable; q=2, a=b=2 impossible.
example : ∃ A B : Finset (Fin 2 → Fin 2), AvoidWords A B ∧ A.card=1 ∧ B.card=2 :=
  (literal_length_two 2 1 2).mpr ⟨1,by unfold Fits; decide +kernel,by unfold capacity; decide +kernel⟩
example : ¬ ∃ A B : Finset (Fin 2 → Fin 2), AvoidWords A B ∧ A.card=2 ∧ B.card=2 := by
  intro H
  obtain ⟨x,hfit,hb⟩ := (literal_length_two 2 2 2).mp H
  have hx : x=0 ∨ x=1 ∨ x=2 := by have := hfit.1; omega
  rcases hx with h | h | h
  · subst x
    norm_num [Fits] at hfit
  · subst x
    norm_num [capacity] at hb
  · subst x
    norm_num [capacity] at hb

-- The empty-alphabet/empty-family boundary is included.
example : ∃ A B : Finset (Fin 2 → Fin 0), AvoidWords A B ∧ A.card=0 ∧ B.card=0 :=
  (literal_length_two 0 0 0).mpr ⟨0,by unfold Fits; decide +kernel,by unfold capacity; decide +kernel⟩

#print axioms avoid_iff_subset
#print axioms fits_lastSet
#print axioms inter_outside_eq_sdiff
#print axioms allowable_card
#print axioms allowable_bound
#print axioms pair_bound
#print axioms pair_necessary
#print axioms extend_to_card
#print axioms exists_A_with_last
#print axioms pair_attainment
#print axioms exact_pair_profile
#print axioms overlap_iff_pair
#print axioms avoid_words_iff_pair
#print axioms map_symm_back
#print axioms literal_length_two
