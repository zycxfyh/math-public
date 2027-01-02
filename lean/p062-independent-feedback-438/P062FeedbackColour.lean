import P062FeedbackDensity
import WildRamseySameColour

/-! P062 actual native case 52a3a198e80ba892bee41422.
Genuine public colourGraph adapter; prior source migration required. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open scoped BigOperators
open WildRamseySameColour
noncomputable section

def colour_degree_sum_goal : Prop :=
  ∀ (q N : ℕ) (c : Fin N → Fin N → Fin q)
    (hc : ∀ x y, c x y = c y x),
    (∑ i : Fin q, degreeSum (colourGraph c hc i) Finset.univ) = N*(N-1)

def dense_colour_common_goal : Prop :=
  ∀ (q N s : ℕ) (c : Fin N → Fin N → Fin q)
    (hc : ∀ x y, c x y = c y x),
    2 ≤ q → 0 < s → 4*s*q+2 ≤ N →
    ∃ (i : Fin q) (P : Finset (Fin N)), P.card = s ∧
      N ≤ (4*q)^s*(common (colourGraph c hc i) Finset.univ P).card

theorem colour_degree_sum : colour_degree_sum_goal := by
  classical
  intro q N c hc
  calc
    _ = ∑ i : Fin q, ∑ x : Fin N, ∑ y : Fin N,
        if (colourGraph c hc i).Adj x y then 1 else 0 := by
      simp only [degreeSum, degreeOn_eq_sum]
    _ = ∑ x : Fin N, ∑ y : Fin N, ∑ i : Fin q,
        if (colourGraph c hc i).Adj x y then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x : Fin N, ∑ y : Fin N, if x ≠ y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : x = y
      · simp [colourGraph,h]
      · have hsum : (∑ i : Fin q, if c x y = i then (1:ℕ) else 0) = 1 := by
          simp
        simpa [colourGraph,h] using hsum
    _ = N*(N-1) := by
      calc
        _ = ∑ _x : Fin N, (N-1) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.sum_filter]
          have he : (Finset.univ : Finset (Fin N)).filter (fun y => x ≠ y) =
              Finset.univ.erase x := by
            ext y
            simp [ne_comm]
          rw [he]
          simp [Finset.card_erase_of_mem]
        _ = _ := by simp

theorem dense_colour_common : dense_colour_common_goal := by
  classical
  intro q N s c hc hq hs hN
  let f (i : Fin q) := degreeSum (colourGraph c hc i) Finset.univ
  have hU : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ f hU
  have hd : N*(N-1) ≤ q*degreeSum (colourGraph c hc i) Finset.univ := by
    calc
      _ = ∑ j : Fin q, f j := (colour_degree_sum q N c hc).symm
      _ ≤ ∑ _j : Fin q, f i := Finset.sum_le_sum hmax
      _ = _ := by simp [f]
  obtain ⟨P,hP,hcommon⟩ := dense_graph_common q N s (colourGraph c hc i) hq hs hN hd
  exact ⟨i,P,hP,hcommon⟩

#print axioms colour_degree_sum
#print axioms dense_colour_common
end
end WildRamseyIndependentFeedbackSpec
