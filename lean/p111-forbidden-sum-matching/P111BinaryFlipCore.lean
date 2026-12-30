import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace P111BinaryFlip
open Finset
variable {I G : Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G]

/-- Abstract finite independent rollback cube; no graph decomposition assertion. -/
theorem binary_cube_bound (S : Finset I) (g : I → G) (z : G) (F : Finset G)
    (hz : z ∉ F) (htwo : ∀ i ∈ S, g i + g i = 0)
    (hforbid : ∀ T : Finset I, T ⊆ S → T.Nonempty →
      z + ∑ i ∈ T, g i ∈ F) :
    2 ^ S.card ≤ F.card + 1 := by
  classical
  let f : Finset I → G := fun T => z + ∑ i ∈ T, g i
  have hinj : (↑S.powerset : Set (Finset I)).InjOn f := by
    intro T hT U hU heq
    have hTs : T ⊆ S := Finset.mem_powerset.mp hT
    have hUs : U ⊆ S := Finset.mem_powerset.mp hU
    have hs : (∑ i ∈ T, g i) = ∑ i ∈ U, g i := add_left_cancel heq
    by_contra hne
    let W := (T \ U) ∪ (U \ T)
    have hWs : W ⊆ S := by
      intro i hi
      change i ∈ (T \ U) ∪ (U \ T) at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hTs (Finset.mem_sdiff.mp hi).1
      · exact hUs (Finset.mem_sdiff.mp hi).1
    have hWn : W.Nonempty := by
      by_contra hn
      apply hne
      ext i
      constructor
      · intro hi
        by_contra hj
        exact hn ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hj⟩)⟩
      · intro hi
        by_contra hj
        exact hn ⟨i, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hj⟩)⟩
    have hd : Disjoint (T \ U) (U \ T) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
    have hdEq : (∑ i ∈ T \ U, g i) = ∑ i ∈ U \ T, g i :=
      Finset.sum_sdiff_eq_sum_sdiff_iff.mpr hs
    have h0 : (∑ i ∈ U \ T, g i) + (∑ i ∈ U \ T, g i) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i hi => htwo i (hUs (Finset.mem_sdiff.mp hi).1)
    have hsum : ∑ i ∈ W, g i = 0 := by
      change ∑ i ∈ (T \ U) ∪ (U \ T), g i = 0
      rw [Finset.sum_union hd, hdEq, h0]
    exact hz (by simpa [hsum] using hforbid W hWs hWn)
  have hmaps : Set.MapsTo f (↑S.powerset : Set (Finset I)) (↑(insert z F) : Set G) := by
    intro T hT
    have hTs : T ⊆ S := Finset.mem_powerset.mp hT
    by_cases hn : T.Nonempty
    · exact Finset.mem_insert_of_mem (hforbid T hTs hn)
    · have h0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [f,h0]
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_powerset, hz] using h

end P111BinaryFlip

