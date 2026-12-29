import LovaszReducedSingleChord
import Mathlib.Tactic.FinCases

namespace LovaszMin.ReducedIntervalMate

def sampleMate (x : Fin 5) : Fin 5 := if x=0 then 2 else if x=2 then 0 else if x=3 then 4 else if x=4 then 3 else 1

def sample : ReducedMate 5 1 where
  mate := sampleMate
  retained := by decide
  involutive := by decide
  noFixed := by decide
  stepOrSame := by
    intro x hx
    fin_cases x <;> simp_all [sampleMate,pathStep,parity]
  noninterlace := by
    intro a b i j hab hij hm hn hp hq hne
    have hleft : parity a=0 := by
      fin_cases a <;> fin_cases b <;> simp_all [sampleMate,parity]
    have hright : parity i=0 := by
      fin_cases i <;> fin_cases j <;> simp_all [sampleMate,parity]
    exact False.elim (hne (hleft.trans hright.symm))

example : chord sample 0 2 := ⟨by decide,by decide,rfl,rfl⟩
example : inside (0 : Fin 5) 2 1 := every_chord_spans sample 0 2 ⟨by decide,by decide,rfl,rfl⟩
example : ConsecutivePair.Valid 2 1 (ConsecutivePair.chordMate 0 1 2) (ConsecutivePair.OneChord 0 2) :=
  ConsecutivePair.odd_delete_one_chord (by decide) (by decide) (by decide) rfl rfl rfl

/-- Actual crossing of an even and an odd virtual chord is excluded;
if the noninterlacing premise were dropped this test would not close. -/
example (M : ReducedMate 7 6) (ha : M.mate 0=4) (hb : M.mate 1=5) : False :=
  M.noninterlace 0 4 1 5 (by decide) (by decide) ha hb rfl rfl (by decide)
    (Or.inl ⟨by decide,by decide,by decide⟩)

#print axioms opposite_interior_closed
#print axioms shorter_from_surplus
#print axioms interval_card_same
#print axioms interval_card_opposite
#print axioms every_chord_spans
#print axioms shortest_chord_even_if_odd
#print axioms single_chord_replacement
end LovaszMin.ReducedIntervalMate
