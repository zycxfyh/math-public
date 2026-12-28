import Group00
import Group01
import Group02
import Group03
import Group04
import Group05
import Group06
import Group07
import Group08
import Group09
import Group10
import Group11
import Group12
import Group13
import Group14
import Group15
import RealLower
namespace CubeCover4

theorem all_masks : CoveredRange 0 65536 := (joinRange (joinRange (joinRange (joinRange coveredGroup00 coveredGroup01) (joinRange coveredGroup02 coveredGroup03)) (joinRange (joinRange coveredGroup04 coveredGroup05) (joinRange coveredGroup06 coveredGroup07))) (joinRange (joinRange (joinRange coveredGroup08 coveredGroup09) (joinRange coveredGroup10 coveredGroup11)) (joinRange (joinRange coveredGroup12 coveredGroup13) (joinRange coveredGroup14 coveredGroup15))))

theorem cover4_upper (S : Finset (Fin 16)) : ExactRealCover S 4 := by
  obtain ⟨ps,hp,hv,he⟩ := exactCover_real S _ (all_masks _ (Nat.zero_le _) (targetMask_lt S))
  refine ⟨ps,hp.trans ?_,hv,he⟩
  split_ifs <;> decide

theorem cover3_except_missing_singleton (S : Finset (Fin 16))
    (h : ∀ v : Fin 16, S ≠ Finset.univ.erase v) : ExactRealCover S 3 := by
  have hn : nearFull (targetMask S)=false := by
    by_contra! hh
    have hh' : nearFull (targetMask S)=true := by cases hval : nearFull (targetMask S) <;> simp_all
    obtain ⟨v,hv⟩ := nearFull_target S (by cases hval : nearFull (targetMask S) <;> simp_all)
    exact h v hv
  have hh := exactCover_real S _ (all_masks _ (Nat.zero_le _) (targetMask_lt S))
  simpa [hn] using hh

/-- Exact maximum among all subsets of the real 4-cube: four hyperplanes
    always suffice, and every missing-singleton target needs four. -/
theorem ec4_exact :
  (∀ S : Finset (Fin 16), ExactRealCover S 4) ∧
  (∀ v : Fin 16, ¬ ExactRealCover (Finset.univ.erase v) 3) :=
  ⟨cover4_upper,no_short_real_cover⟩

theorem needs_four_iff_missing_singleton (S : Finset (Fin 16)) :
    (¬ ExactRealCover S 3) ↔ ∃ v : Fin 16, S=Finset.univ.erase v := by
  constructor
  · contrapose!
    exact cover3_except_missing_singleton S
  · rintro ⟨v,rfl⟩
    exact no_short_real_cover v

#print axioms all_masks
#print axioms cover4_upper
#print axioms cover3_except_missing_singleton
#print axioms ec4_exact
#print axioms needs_four_iff_missing_singleton
end CubeCover4



