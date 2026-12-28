module
public import RunGameZ.SharpOnset.Opening
public import RunGameZ.Normal65SmallResult
import Mathlib.Tactic

@[expose] public section
namespace RunGameZ.SharpOnset

def FirstWin (n : ℕ) : Prop :=
  NormalWin 6 5 ([] : List (Fin n))

def Draw18 : Prop :=
  ¬ FirstWin 18 ∧ ¬ NormalLoss 6 5 ([] : List (Fin 18))

theorem firstWin_ge19 (n : ℕ) (hn : 19 ≤ n) : FirstWin n := by
  by_cases h21 : 21 ≤ n
  · exact normal_6_5_fin_ge_21 n h21
  · have hcases : n = 19 ∨ n = 20 := by omega
    rcases hcases with rfl | rfl
    · exact RunGameZ.Normal65Small.fin19_win
    · exact RunGameZ.Normal65Small.fin20_win

theorem draw18 : Draw18 := by
  exact RunGameZ.Normal65Small.fin18_draw

theorem eventualFirstWin_iff (k : ℕ) :
    (∀ n : ℕ, k ≤ n → FirstWin n) ↔ 19 ≤ k := by
  constructor
  · intro h
    by_contra hn
    have hle : k ≤ 18 := by omega
    exact draw18.1 (h 18 hle)
  · intro h n hn
    exact firstWin_ge19 n (le_trans h hn)

theorem sharp_onset_19 :
    (∀ n : ℕ, 19 ≤ n → FirstWin n) ∧ Draw18 ∧
    (∀ k : ℕ, (∀ n : ℕ, k ≤ n → FirstWin n) → 19 ≤ k) :=
  ⟨firstWin_ge19, draw18, fun k hk => (eventualFirstWin_iff k).mp hk⟩

example : checkSFReply 6 5 pRoot [((0,0),21)] 2065 = false := by rfl

#print axioms firstWin_ge19
#print axioms draw18
#print axioms sharp_onset_19
#print axioms eventualFirstWin_iff

end RunGameZ.SharpOnset
