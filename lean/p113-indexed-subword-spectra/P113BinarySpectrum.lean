import P113BinaryConcat
import P113BinaryParity

namespace P113Binary

def Attainable (k n : ℕ) : Prop := ∃ w : List Bool, w.length = n ∧ SymWord k w

theorem attainable_zero (k : ℕ) : Attainable k 0 := ⟨[], rfl, sym_nil k⟩

theorem attainable_add {k n m : ℕ}
    (hn : Attainable k n) (hm : Attainable k m) : Attainable k (n + m) := by
  obtain ⟨u, hu, hsu⟩ := hn
  obtain ⟨v, hv, hsv⟩ := hm
  exact ⟨u ++ v, by simp [hu, hv], sym_append hsu hsv⟩

theorem attainable_mul {k n : ℕ} (h : Attainable k n) (r : ℕ) :
    Attainable k (n * r) := by
  induction r with
  | zero => simpa using attainable_zero k
  | succ r ih => simpa [Nat.mul_succ] using attainable_add ih h

theorem attainable_pow (k : ℕ) : Attainable k (2 ^ k) :=
  ⟨tm k, tm_length k, tm_symmetric k⟩

theorem even_len {k : ℕ} {w : List Bool} (h : SymWord k w) (hk : 1 ≤ k) :
    2 ∣ w.length := by
  simpa using even_choose_succ h 0 hk

theorem four_dvd_len {k : ℕ} {w : List Bool} (h : SymWord k w) (hk : 2 ≤ k) :
    4 ∣ w.length := by
  simpa using power_dvd_len h 1 (by simpa using hk)

theorem length_spectrum_one (n : ℕ) : Attainable 1 n ↔ 2 ∣ n := by
  constructor
  · rintro ⟨w, rfl, hw⟩; exact even_len hw (by decide)
  · rintro ⟨r, rfl⟩; exact attainable_mul (attainable_pow 1) r

theorem length_spectrum_two (n : ℕ) : Attainable 2 n ↔ 4 ∣ n := by
  constructor
  · rintro ⟨w, rfl, hw⟩; exact four_dvd_len hw (by decide)
  · rintro ⟨r, rfl⟩; exact attainable_mul (attainable_pow 2) r

/-- Explicit primitive length 12, not a repetition of the length-8 word. -/
def word12 : List Bool :=
  [true,false,true,false,false,false,true,true,true,false,true,false]

theorem word12_len : word12.length = 12 := rfl

theorem word12_sym : SymWord 3 word12 := by
  intro p hp
  cases p with
  | nil => decide
  | cons a p =>
    cases p with
    | nil => cases a <;> decide
    | cons b p =>
      cases p with
      | nil => cases a <;> cases b <;> decide
      | cons c p =>
        cases p with
        | nil => cases a <;> cases b <;> cases c <;> decide
        | cons d p => simp only [List.length_cons] at hp; omega

theorem unattainable_four : ¬ Attainable 3 4 := by
  rintro ⟨w, hl, h⟩
  cases w with
  | nil => simp at hl
  | cons a w =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      cases w with
      | nil => simp at hl
      | cons c w =>
        cases w with
        | nil => simp at hl
        | cons d w =>
          cases w with
          | cons e w => simp only [List.length_cons] at hl; omega
          | nil =>
            have h0 := h [false] (by decide)
            have h1 := h [false,false,true] (by decide)
            cases a <;> cases b <;> cases c <;> cases d <;>
              simp [flip, occ] at h0 h1

theorem length_spectrum_three (n : ℕ) :
    Attainable 3 n ↔ n = 0 ∨ ∃ r : ℕ, 2 ≤ r ∧ n = 4*r := by
  constructor
  · rintro ⟨w, hl, h⟩
    obtain ⟨r, hr⟩ := four_dvd_len h (by decide)
    by_cases hz : r = 0
    · left; omega
    · right
      have hne : r ≠ 1 := by
        intro he
        apply unattainable_four
        exact ⟨w, by omega, h⟩
      exact ⟨r, by omega, by omega⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact attainable_zero 3
    · have h8 : Attainable 3 8 := attainable_pow 3
      have h12 : Attainable 3 12 := ⟨word12, word12_len, word12_sym⟩
      by_cases he : r % 2 = 0
      · have ht := attainable_mul h8 (r/2)
        simpa only [show 8*(r/2) = 4*r by omega] using ht
      · have ht := attainable_add h12 (attainable_mul h8 ((r-3)/2))
        simpa only [show 12+8*((r-3)/2) = 4*r by omega] using ht

end P113Binary
