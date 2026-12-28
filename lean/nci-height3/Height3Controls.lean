/- Small exact, independent anti-vacuity controls, no census. -/
import Height3OriginalInterface
set_option autoImplicit false

namespace NCIHeight3.Poset.Controls

def zeroBottomDiamond : FiniteBoundedPoset (Fin 5) where
  elems := List.finRange 5
  nodup := by decide
  complete := List.mem_finRange
  bot := 0
  top := 4
  leB x y := decide (x = y ∨ x = 0 ∨ y = 4 ∨ (x = 1 ∧ (y = 2 ∨ y = 3)))
  refl := by decide
  antisymm := by decide
  trans := by decide
  bot_le := by decide
  le_top := by decide

theorem zeroHeight : HeightThree zeroBottomDiamond := by
  unfold HeightThree Lt Le
  decide

theorem zeroMu : canonicalMu zeroBottomDiamond 0 = 0 := by decide

theorem zeroCoatomCount : mCoatoms zeroBottomDiamond = 2 := by decide

theorem zeroSharedCount : nShared zeroBottomDiamond = 1 := by decide

theorem zeroBottomForbidden : ¬ LeafAllowed zeroBottomDiamond
    (canonicalMu zeroBottomDiamond) 0 := by
  intro h
  exact h.2 zeroMu

theorem zeroOriginal : ∃ d : DaTree (Fin 5),
    LeftLinearDa d ∧ DaEvaluates zeroBottomDiamond
    (canonicalMu zeroBottomDiamond) d (target zeroBottomDiamond) := by
  obtain ⟨mu, hm, _, hd, _⟩ := height3OriginalDaAndToggle zeroBottomDiamond zeroHeight
  rw [mobius_unique zeroBottomDiamond zeroHeight hm] at hd
  exact hd

def nonzeroBottomDiamond : FiniteBoundedPoset (Fin 4) where
  elems := List.finRange 4
  nodup := by decide
  complete := List.mem_finRange
  bot := 0
  top := 3
  leB x y := decide (x = y ∨ x = 0 ∨ y = 3)
  refl := by decide
  antisymm := by decide
  trans := by decide
  bot_le := by decide
  le_top := by decide

theorem nonzeroHeight : HeightThree nonzeroBottomDiamond := by
  unfold HeightThree Lt Le
  decide

theorem nonzeroMu : canonicalMu nonzeroBottomDiamond 0 = 1 := by decide

theorem nonzeroTopForbidden : ¬ LeafAllowed nonzeroBottomDiamond
    (canonicalMu nonzeroBottomDiamond) 3 := by
  intro h
  exact h.1 rfl

theorem nonzeroOriginal : ∃ vs : List (Fin 4),
    OriginalToggle nonzeroBottomDiamond (canonicalMu nonzeroBottomDiamond) vs ∧
    ∀ x, toggleParity nonzeroBottomDiamond vs x = decide (x ≠ nonzeroBottomDiamond.top) := by
  obtain ⟨mu, hm, _, _, hv⟩ :=
    height3OriginalDaAndToggle nonzeroBottomDiamond nonzeroHeight
  rw [mobius_unique nonzeroBottomDiamond nonzeroHeight hm] at hv
  exact hv

def single : FiniteBoundedPoset (Fin 1) where
  elems := List.finRange 1
  nodup := by decide
  complete := List.mem_finRange
  bot := 0
  top := 0
  leB _ _ := true
  refl := by decide
  antisymm := by decide
  trans := by decide
  bot_le := by decide
  le_top := by decide

theorem singleHeight : HeightThree single := by
  unfold HeightThree Lt Le
  decide

theorem singleMu : canonicalMu single 0 = 1 := by decide

theorem singleOriginal : ∃ d : DaTree (Fin 1), LeftLinearDa d ∧
    DaEvaluates single (canonicalMu single) d (target single) := by
  obtain ⟨mu, hm, _, hd, _⟩ := height3OriginalDaAndToggle single singleHeight
  rw [mobius_unique single singleHeight hm] at hd
  exact hd

def tooTall : FiniteBoundedPoset (Fin 5) where
  elems := List.finRange 5
  nodup := by decide
  complete := List.mem_finRange
  bot := 0
  top := 4
  leB x y := decide (x ≤ y)
  refl := by decide
  antisymm := by decide
  trans := by decide
  bot_le := by decide
  le_top := by decide

theorem tooTallRejected : ¬ HeightThree tooTall := by
  intro h
  apply h 0 1 2 3 4
  unfold Lt Le
  decide

#print axioms zeroHeight
#print axioms zeroMu
#print axioms zeroCoatomCount
#print axioms zeroSharedCount
#print axioms zeroBottomForbidden
#print axioms zeroOriginal
#print axioms nonzeroHeight
#print axioms nonzeroMu
#print axioms nonzeroTopForbidden
#print axioms nonzeroOriginal
#print axioms singleHeight
#print axioms singleMu
#print axioms singleOriginal
#print axioms tooTallRejected
end NCIHeight3.Poset.Controls

