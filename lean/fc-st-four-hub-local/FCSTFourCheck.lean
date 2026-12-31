/- Split after actual interpreter memory cap: nine disjoint nonvacuous
   third/fourth-letter slices. The other three are adjacent-equal. -/
import FCSTFourSlice01
import FCSTFourSlice02
import FCSTFourSlice03
import FCSTFourSlice20
import FCSTFourSlice21
import FCSTFourSlice23
import FCSTFourSlice30
import FCSTFourSlice31
import FCSTFourSlice32
namespace FCSTFour

theorem fin4_values : ∀ b : Fin 4, b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by decide +kernel

theorem no_same_middle (a c d e f : Fin 4) : ¬ AdjacentNE (word8 a a c d e f) := by
  intro h
  exact h (2 : Fin 7) (by simp [word8])

theorem covered_third_zero : ∀ b c d e f : Fin 4,
    AdjacentNE (word8 0 b c d e f) → Covered (word8 0 b c d e f) := by
  intro b c d e f h
  rcases fin4_values b with rfl|rfl|rfl|rfl
  · exact False.elim (no_same_middle 0 c d e f h)
  · exact covered_01 c d e f h
  · exact covered_02 c d e f h
  · exact covered_03 c d e f h

theorem covered_third_two : ∀ b c d e f : Fin 4,
    AdjacentNE (word8 2 b c d e f) → Covered (word8 2 b c d e f) := by
  intro b c d e f h
  rcases fin4_values b with rfl|rfl|rfl|rfl
  · exact covered_20 c d e f h
  · exact covered_21 c d e f h
  · exact False.elim (no_same_middle 2 c d e f h)
  · exact covered_23 c d e f h

theorem covered_third_three : ∀ b c d e f : Fin 4,
    AdjacentNE (word8 3 b c d e f) → Covered (word8 3 b c d e f) := by
  intro b c d e f h
  rcases fin4_values b with rfl|rfl|rfl|rfl
  · exact covered_30 c d e f h
  · exact covered_31 c d e f h
  · exact covered_32 c d e f h
  · exact False.elim (no_same_middle 3 c d e f h)

theorem covered_normalized (w : Fin 8 → Fin 4) (h0 : w 0=0) (h1 : w 1=1)
    (hne : AdjacentNE w) : Covered w := by
  have hn : w 2≠1 := by
    have he := hne (1 : Fin 7)
    change w 1≠w 2 at he
    rw [h1] at he
    exact he.symm
  have hc : w 2=0 ∨ w 2=2 ∨ w 2=3 := by
    have hh : ∀ a : Fin 4, a≠1 → a=0 ∨ a=2 ∨ a=3 := by decide +kernel
    exact hh (w 2) hn
  have heq := word8_represent w h0 h1
  have hgood : AdjacentNE (word8 (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) := by
    rw [heq]
    exact hne
  have h : Covered (word8 (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) := by
    rcases hc with h2|h2|h2
    · rw [h2] at hgood ⊢
      exact covered_third_zero _ _ _ _ _ hgood
    · rw [h2] at hgood ⊢
      exact covered_third_two _ _ _ _ _ hgood
    · rw [h2] at hgood ⊢
      exact covered_third_three _ _ _ _ _ hgood
  rwa [heq] at h

/-- Arbitrary actual labels; the route uses each distinct hub at most
    once, even when its representative position differs. -/
theorem four_hub_word_detour (w : Fin 8 → Fin 4) (hne : AdjacentNE w) :
    ∃ p : List Token, RouteOK w p := by
  have hn := hne (0 : Fin 7)
  change w 0≠w 1 at hn
  obtain ⟨a,b,c,d,hi,h0,h1⟩ := normalize_pair (w 0) (w 1) hn
  let f := labelRename a b c d
  have hf : Function.Injective f := fun _ _ h => hi _ _ h
  have hne' : AdjacentNE (f ∘ w) := by
    intro i h
    exact hne i (hf h)
  have hc := covered_normalized (f ∘ w) h0 h1 hne'
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hc
  exact ⟨p,route_pull w f hf p (of_decide_eq_true hp)⟩

end FCSTFour
