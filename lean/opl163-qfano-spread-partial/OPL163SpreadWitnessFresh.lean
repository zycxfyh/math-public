import OPL163SpreadWitnessData
import OPL163SpreadPartialAudit
namespace OPL163

theorem tripleTwo :
    (isSpread (spread 39) ∧ ∀ h : Point, labelValid 39 h) ∧
    (isSpread (spread 46) ∧ ∀ h : Point, labelValid 46 h) ∧
    (isSpread (spread 50) ∧ ∀ h : Point, labelValid 50 h) ∧
    (Disjoint (spread 39) (spread 46) ∧ Disjoint (spread 39) (spread 50) ∧ Disjoint (spread 46) (spread 50) ∧ good3 39 46 50 = 2) := by
  exact ⟨witnessData39, witnessData46, witnessData50, by decide⟩
#print axioms tripleTwo

theorem tripleSeven :
    (isSpread (spread 39) ∧ ∀ h : Point, labelValid 39 h) ∧
    (isSpread (spread 46) ∧ ∀ h : Point, labelValid 46 h) ∧
    (isSpread (spread 48) ∧ ∀ h : Point, labelValid 48 h) ∧
    (Disjoint (spread 39) (spread 46) ∧ Disjoint (spread 39) (spread 48) ∧ Disjoint (spread 46) (spread 48) ∧ good3 39 46 48 = 7) := by
  exact ⟨witnessData39, witnessData46, witnessData48, by decide⟩
#print axioms tripleSeven

theorem quadrupleTwo :
    (isSpread (spread 31) ∧ ∀ h : Point, labelValid 31 h) ∧
    (isSpread (spread 35) ∧ ∀ h : Point, labelValid 35 h) ∧
    (isSpread (spread 41) ∧ ∀ h : Point, labelValid 41 h) ∧
    (isSpread (spread 54) ∧ ∀ h : Point, labelValid 54 h) ∧
    (Disjoint (spread 31) (spread 35) ∧ Disjoint (spread 31) (spread 41) ∧ Disjoint (spread 31) (spread 54) ∧ Disjoint (spread 35) (spread 41) ∧ Disjoint (spread 35) (spread 54) ∧ Disjoint (spread 41) (spread 54) ∧ good4 31 35 41 54 = 2) := by
  exact ⟨witnessData31, witnessData35, witnessData41, witnessData54, by decide⟩
#print axioms quadrupleTwo

theorem quadrupleSeven :
    (isSpread (spread 31) ∧ ∀ h : Point, labelValid 31 h) ∧
    (isSpread (spread 36) ∧ ∀ h : Point, labelValid 36 h) ∧
    (isSpread (spread 43) ∧ ∀ h : Point, labelValid 43 h) ∧
    (isSpread (spread 48) ∧ ∀ h : Point, labelValid 48 h) ∧
    (Disjoint (spread 31) (spread 36) ∧ Disjoint (spread 31) (spread 43) ∧ Disjoint (spread 31) (spread 48) ∧ Disjoint (spread 36) (spread 43) ∧ Disjoint (spread 36) (spread 48) ∧ Disjoint (spread 43) (spread 48) ∧ good4 31 36 43 48 = 7) := by
  exact ⟨witnessData31, witnessData36, witnessData43, witnessData48, by decide⟩
#print axioms quadrupleSeven

#print axioms witnessData31
#print axioms witnessData35
#print axioms witnessData36
#print axioms witnessData39
#print axioms witnessData41
#print axioms witnessData43
#print axioms witnessData46
#print axioms witnessData48
#print axioms witnessData50
#print axioms witnessData54
end OPL163
