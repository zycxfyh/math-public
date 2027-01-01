import OPL144M9Orbit

open OPL144

example : (2 : Nat) ∉ f8Codes := by decide
example : sqIter9 3 28 = 28 := by decide
example : orbit9.contains 0 = false := by
  cases h : orbit9.contains 0 with
  | false => rfl
  | true =>
    have hm : 0 ∈ orbit9 := List.contains_iff_mem.mp h
    have hh := List.all_eq_true.mp orbit9_avoids_fixed 0 hm
    have hf : f8Codes.contains 0 = true := by decide
    rw [hf] at hh
    cases hh
#print axioms irreducible_check9
#print axioms fixed8_codes_exact
#print axioms orbit9_size
#print axioms orbit9_avoids_fixed
#print axioms orbit9_covers_outside
