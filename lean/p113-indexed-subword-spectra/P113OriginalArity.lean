import P113OriginalBh
import P113SmallArityAudit

namespace P113Ternary
open OriginalBh

theorem four_dvd_power {h : ℕ} (hh : 2≤h) : (4:ℤ)∣((2^h:ℕ):ℤ) := by
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨((2^n:ℕ):ℤ),?_⟩
  rw [he,pow_add,Nat.cast_mul]
  norm_num

theorem eight_dvd_power {h : ℕ} (hh : 3≤h) : (8:ℤ)∣((2^h:ℕ):ℤ) := by
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨((2^n:ℕ):ℤ),?_⟩
  rw [he,pow_add,Nat.cast_mul]
  norm_num

/-- Original B_h term syntax, h≥2, arbitrary modulus N. -/
theorem original_order1 {h r N : ℕ} (hh : 2≤h) (hr : 2≤r) (t : Tm r) :
    ¬GlobalModSym t (@OriginalBh.m h) (eO : B h) 1 N :=
  no_order1_term (model (h:=h)) (four_dvd_power hh) hr t

theorem original_order2 {h r N : ℕ} (hh : 3≤h) (hr : 6≤r ∨ r=4) (t : Tm r) :
    ¬GlobalModSym t (@OriginalBh.m h) (eO : B h) 2 N :=
  no_order2_term (model (h:=h)) (eight_dvd_power hh) hr t

theorem original_order3 {h r N : ℕ} (hh : 3≤h) (hr : 14≤r) (t : Tm r) :
    ¬GlobalModSym t (@OriginalBh.m h) (eO : B h) 3 N :=
  no_order3_term (model (h:=h)) (eight_dvd_power hh) hr t

/-- Nonvacuous actual original ternary operation, with x and y genuinely
distinct, not merely a postulated model satisfying contradictory guards. -/
theorem bh3_distinct_letters : (eX : B 3) ≠ eY := by
  intro he
  have hz := (fixed_iff (eX : B 3)).mp he.symm
  exact (by decide : (1:ZMod (2^3))≠0) hz

theorem bh3_projection_control :
    (m (eX : B 3) eO eX).1=2 := by
  change (1:ZMod 8)-0+1=2
  decide +kernel

#print axioms Tm.coeff_sum
#print axioms sym_deck_map
#print axioms observations_from_global
#print axioms no_order1_term
#print axioms no_order2_term
#print axioms no_order3_term
#print axioms OriginalBh.nu_eq_height
#print axioms OriginalBh.fixed_iff
#print axioms OriginalBh.sigma_commutes
#print axioms OriginalBh.maltsev_left
#print axioms OriginalBh.maltsev_right
#print axioms original_order1
#print axioms original_order2
#print axioms original_order3
#print axioms bh3_distinct_letters
#print axioms bh3_projection_control
#print axioms five_linear_counter
end P113Ternary
