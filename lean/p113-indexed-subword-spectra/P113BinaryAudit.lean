import P113BinarySpectrum

namespace P113Binary

/-- Exact original indexed-subword formulation, with no deduplication. -/
theorem native_spectrum_three (n : ℕ) :
    (∃ w : List Bool, w.length = n ∧ ∀ p : List Bool, p.length ≤ 3 →
      (w.sublistsLen p.length).count p =
        ((flip w).sublistsLen p.length).count p) ↔
      n = 0 ∨ ∃ r : ℕ, 2 ≤ r ∧ n = 4*r := by
  rw [← length_spectrum_three]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, (sym_native_iff 3 w).mpr hs⟩
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, (sym_native_iff 3 w).mp hs⟩

theorem native_power_necessary {k : ℕ} {w : List Bool}
    (hs : ∀ p : List Bool, p.length ≤ k →
      (w.sublistsLen p.length).count p =
        ((flip w).sublistsLen p.length).count p)
    (r : ℕ) (hr : 2^r ≤ k) : 2^(r+1) ∣ w.length :=
  power_dvd_len ((sym_native_iff k w).mpr hs) r hr

example : occ [false,false,true] word12 = 28 := by decide
example : occ [true,true,false] word12 = 28 := by decide
example : occ [false,true,false] word12 = 34 := by decide
example : (([false,false,true,true] : List Bool).sublistsLen 1).count [false] = 2 := by decide
example : ¬ SymWord 3 [false,false,true,true] := by
  intro h
  have hh := h [false,false,true] (by decide)
  exact (by decide : occ [false,false,true] [false,false,true,true] ≠
    occ (flip [false,false,true]) [false,false,true,true]) hh

#check occ_native
#check sym_native_iff
#check sym_append
#check tm_symmetric
#check power_dvd_len
#check length_spectrum_one
#check length_spectrum_two
#check length_spectrum_three
#check native_spectrum_three
#check native_power_necessary

#print axioms occ_native
#print axioms sym_native_iff
#print axioms even_choose_succ
#print axioms sym_append
#print axioms sym_double
#print axioms tm_symmetric
#print axioms power_dvd_len
#print axioms word12_sym
#print axioms unattainable_four
#print axioms length_spectrum_one
#print axioms length_spectrum_two
#print axioms length_spectrum_three
#print axioms native_spectrum_three
#print axioms native_power_necessary

end P113Binary
