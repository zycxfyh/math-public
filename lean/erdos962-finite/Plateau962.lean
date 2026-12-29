import Original962
import PlateauData

/- This file uses the public statement k and its original prime-divisor predicate.
   The only new finite evidence is checked by scanOK in the imported row modules. -/
namespace Erdos962Finite.Extension

open Erdos962Finite.Original

theorem classified {m t : ℕ} (hm : m ≤ 11687025) (ht : 209 ≤ t) :
    Good m t ↔ ((m = 9176328 ∨ m = 11466126) ∧ t ≤ 209) ∨
                   (m = 11687025 ∧ t ≤ 238) := by
  by_cases h : m ≤ 10000000
  · constructor
    · intro hg
      have he := (Data.exactUnique m).mp ⟨h,good_mono ht hg⟩
      have hu : t ≤ 209 := le_of_not_gt (fun hn => Data.upper t hn ⟨m,h,hg⟩)
      exact Or.inl ⟨Or.inl he,hu⟩
    · intro hr
      have he : m = 9176328 := by omega
      have ht' : t = 209 := by omega
      rw [ht']
      exact ((Data.exactUnique m).mpr he).2
  · rw [afterTenMillion (by omega) hm ht]
    omega

/-- Exactly the maximal interval on which the original bounded maximum is 209. -/
theorem plateau_iff (n : ℕ) :
    k n = 209 ↔ 9176328 ≤ n ∧ n ≤ 11687024 := by
  classical
  rw [greatest_eq, greatestK, Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨_,hpos,hneg⟩
    obtain ⟨m,hm,good⟩ := hpos (by decide)
    have upper : n ≤ 11687024 := by
      by_contra h
      apply hneg (show 209 < 238 by decide) (by omega)
      exact ⟨11687025,by omega,(classified (by decide) (by decide)).mpr (by omega)⟩
    have h := (classified (by omega) le_rfl).mp good
    omega
  · rintro ⟨a,b⟩
    refine ⟨by omega,fun _ => ⟨9176328,a,((Data.exactUnique _).mpr rfl).2⟩,?_⟩
    intro t ht _ h
    obtain ⟨m,hm,hgood⟩ := h
    have := (classified (by omega) ht.le).mp hgood
    omega

theorem plateau_starts (m n : ℕ) (hn : n ≤ 11687024) :
    (m ≤ n ∧ ∀ i ∈ Set.Icc (1 : ℕ) 209, ∃ p : ℕ, p.Prime ∧ 209 < p ∧ p ∣ m+i) ↔
    m ≤ n ∧ (m = 9176328 ∨ m = 11466126) := by
  have h : (∀ i ∈ Set.Icc (1 : ℕ) 209, ∃ p : ℕ, p.Prime ∧ 209 < p ∧ p ∣ m+i) ↔
      Good m 209 := ⟨fun h i l u => h i ⟨l,u⟩,fun h i hi => h i hi.1 hi.2⟩
  rw [h]
  by_cases hm : m ≤ n
  · rw [classified (by omega) le_rfl]
    omega
  · simp [hm]

/-- The first N after the plateau jumps to 238. No larger k is admissible. -/
theorem jump : k 11687025 = 238 := by
  classical
  rw [greatest_eq, greatestK, Nat.findGreatest_eq_iff]
  refine ⟨by decide,fun _ => ⟨11687025,le_rfl,?_⟩,?_⟩
  · exact (classified le_rfl (by decide)).mpr (by omega)
  · intro t ht _ h
    obtain ⟨m,hm,hgood⟩ := h
    have := (classified hm (show 209 ≤ t by omega)).mp hgood
    omega

/-- All eligible starts for 210,...,238 at the jump, in the original language. -/
theorem jump_starts (t m : ℕ) (ht : 210 ≤ t) (hu : t ≤ 238) :
    (m ≤ 11687025 ∧ ∀ i ∈ Set.Icc (1 : ℕ) t, ∃ p : ℕ, p.Prime ∧ t < p ∧ p ∣ m+i) ↔
      m = 11687025 := by
  have h : (∀ i ∈ Set.Icc (1 : ℕ) t, ∃ p : ℕ, p.Prime ∧ t < p ∧ p ∣ m+i) ↔
      Good m t := ⟨fun h i l u => h i ⟨l,u⟩,fun h i hi => h i hi.1 hi.2⟩
  rw [h]
  by_cases hm : m ≤ 11687025
  · rw [classified hm (show 209 ≤ t by omega)]
    omega
  · omega

end Erdos962Finite.Extension
