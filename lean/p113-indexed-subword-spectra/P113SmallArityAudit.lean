import P113SmallArity
import Mathlib.Data.Fintype.Basic

namespace P113Ternary
open Letter

def alternating (i : ℕ) : ℤ := if i%2=0 then 1 else -1

def letterOfFin (i : Fin 3) : Letter :=
  if i.val=0 then x else if i.val=1 then y else o

theorem letterOfFin_surj : Function.Surjective letterOfFin := by
  intro a
  cases a
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- Only a fixed 3^5 case check, using three necessary symmetric-deck
equalities. It certifies the linear-method obstruction at arity five,
not existence of an actual symmetric algebraic term. -/
theorem five_checks : ∀ a b c d e : Fin 3,
    let w := [letterOfFin a,letterOfFin b,letterOfFin c,letterOfFin d,letterOfFin e]
    occ [x] w=occ [y] w →
    occ [x,y] w=occ [y,x] w →
    occ [x,o] w=occ [y,o] w →
    occupiedSum alternating 0 w%8=0 := by decide +kernel

theorem five_linear_counter : ObservesAt 2 8 5 alternating := by
  intro w hw hs
  obtain ⟨a,b,c,d,e,he⟩ : ∃ a b c d e : Letter,w=[a,b,c,d,e] := by
    cases w with
    | nil => simp at hw
    | cons a w =>
      cases w with
      | nil => simp at hw
      | cons b w =>
        cases w with
        | nil => simp at hw
        | cons c w =>
          cases w with
          | nil => simp at hw
          | cons d w =>
            cases w with
            | nil => simp at hw
            | cons e w =>
              have hlen : w.length+5=5 := hw
              have hn : w.length=0 := by omega
              rw [List.length_eq_zero_iff.mp hn]
              exact ⟨a,b,c,d,e,rfl⟩
  obtain ⟨a,rfl⟩ := letterOfFin_surj a
  obtain ⟨b,rfl⟩ := letterOfFin_surj b
  obtain ⟨c,rfl⟩ := letterOfFin_surj c
  obtain ⟨d,rfl⟩ := letterOfFin_surj d
  obtain ⟨e,rfl⟩ := letterOfFin_surj e
  subst w
  apply five_checks a b c d e
  · exact hs [x] (by decide)
  · exact hs [x,y] (by decide)
  · exact hs [x,o] (by decide)

theorem five_total_odd : block alternating 0 5%2=1 := by decide

#print axioms order_one_total_even
#print axioms order_two_total_even
#print axioms order_two_four_even
#print axioms five_linear_counter
#print axioms five_total_odd
end P113Ternary
