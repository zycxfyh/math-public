import OPL144Code
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff

namespace OPL144
open Polynomial
open scoped BigOperators
noncomputable section

abbrev Poly := Polynomial (ZMod 2)

def bitCoeff (b : Bool) : ZMod 2 := if b then 1 else 0

def polyCode (n a : Nat) : Poly :=
  ∑ i ∈ Finset.range n, monomial i (bitCoeff (a.testBit i))

theorem polyCode_coeff (n a i : Nat) :
    (polyCode n a).coeff i = if i < n then bitCoeff (a.testBit i) else 0 := by
  simp only [polyCode, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq, Finset.mem_range]

theorem bitCoeff_inj : Function.Injective bitCoeff := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitCoeff]

theorem bitCoeff_xor (a b : Bool) :
    bitCoeff (a ^^ b) = bitCoeff a + bitCoeff b := by
  cases a <;> cases b <;> decide

theorem polyCode_xor (n a b : Nat) :
    polyCode n (Nat.xor a b) = polyCode n a + polyCode n b := by
  ext i
  rw [coeff_add, polyCode_coeff, polyCode_coeff, polyCode_coeff]
  by_cases h : i < n
  · simp only [h, if_pos, Nat.xor_eq, Nat.testBit_xor, bitCoeff_xor]
  · simp [h]

@[simp] theorem polyCode_zero (n : Nat) : polyCode n 0 = 0 := by
  ext i
  simp [polyCode_coeff, bitCoeff]

@[simp] theorem polyCode_width_zero (a : Nat) : polyCode 0 a = 0 := by
  ext i
  simp [polyCode_coeff]

theorem polyCode_weaken {n N a : Nat} (hn : n ≤ N) (ha : a < 2^n) :
    polyCode N a = polyCode n a := by
  ext i
  rw [polyCode_coeff, polyCode_coeff]
  by_cases hi : i < n
  · simp [hi, lt_of_lt_of_le hi hn]
  · have hf : a.testBit i = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hf, bitCoeff]

theorem polyCode_inj {n a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (h : polyCode n a = polyCode n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := congrArg (fun f : Poly => f.coeff i) h
    simp only [polyCode_coeff, hi, if_pos] at hc
    exact bitCoeff_inj hc
  · have he : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha he),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb he)]

theorem polyCode_degree (n a : Nat) : (polyCode n a).degree < n := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  simp [polyCode_coeff, not_lt_of_ge hi]

theorem polyCode_shift (n k a : Nat) :
    polyCode (n+k) (a * 2^k) = X^k * polyCode n a := by
  ext i
  rw [polyCode_coeff, Polynomial.coeff_X_pow_mul', polyCode_coeff, Nat.testBit_mul_two_pow]
  by_cases hi : k ≤ i
  · have hh : i < n+k ↔ i-k < n := by omega
    simp [hi, hh]
  · simp [hi, bitCoeff]

theorem polyCode_split (n a : Nat) :
    polyCode (n+1) a = C (if a % 2 = 1 then 1 else 0) + X * polyCode n (a/2) := by
  ext i
  cases i with
  | zero =>
      rw [coeff_add, coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
      simp [polyCode_coeff, bitCoeff, Nat.testBit_zero]
  | succ i =>
      rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, polyCode_coeff, polyCode_coeff,
        Nat.testBit_succ]
      simp

theorem polyCode_monic_degree {d a : Nat} (ha : 2^d ≤ a) (hb : a < 2^(d+1)) :
    (polyCode (d+1) a).Monic ∧ (polyCode (d+1) a).natDegree = d := by
  have hc : (polyCode (d+1) a).coeff d = 1 := by
    simp [polyCode_coeff, bitCoeff, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ha hb]
  have hn : (polyCode (d+1) a).natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [polyCode_coeff, show ¬ i < d+1 from by omega]
  have hd : (polyCode (d+1) a).natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hn (by simp [hc])
  exact ⟨by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hd, hc], hd⟩

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  have he : a.val = 0 ∨ a.val = 1 := by omega
  rcases he with he | he
  · left; rw [← ZMod.natCast_zmod_val a, he]; rfl
  · right; rw [← ZMod.natCast_zmod_val a, he]; rfl

def encodePoly : Nat → Poly → Nat
  | 0, _ => 0
  | n+1, f => encodePoly n f + if f.coeff n = 1 then 2^n else 0

theorem encodePoly_lt (n : Nat) (f : Poly) : encodePoly n f < 2^n := by
  induction n with
  | zero => simp [encodePoly]
  | succ n ih =>
      rw [encodePoly, Nat.pow_succ]
      split <;> omega

theorem encodePoly_bits (n : Nat) (f : Poly) (i : Nat) (hi : i<n) :
    bitCoeff ((encodePoly n f).testBit i) = f.coeff i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [encodePoly]
      by_cases he : i=n
      · subst i
        have hlow := Nat.testBit_lt_two_pow (encodePoly_lt n f)
        rcases zmod2_cases (f.coeff n) with hz | ho
        · simp [hz, hlow, bitCoeff]
        · rw [if_pos ho]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hlow]
          simpa [bitCoeff] using ho.symm
      · have hn : i<n := by omega
        by_cases hh : f.coeff n=1
        · rw [if_pos hh, Nat.add_comm, Nat.testBit_two_pow_add_gt hn]
          exact ih i hn
        · simpa [hh] using ih i hn

theorem polyCode_encode (n : Nat) (f : Poly) (hf : f.degree < n) :
    polyCode n (encodePoly n f) = f := by
  ext i
  rw [polyCode_coeff]
  by_cases hi : i<n
  · rw [if_pos hi, encodePoly_bits n f i hi]
  · rw [if_neg hi, (Polynomial.degree_lt_iff_coeff_zero _ _).mp hf i (by omega)]

theorem monic_has_code {f : Poly} (hf : f.Monic) :
    ∃ a : Nat, 2^f.natDegree ≤ a ∧ a < 2^(f.natDegree+1) ∧
      polyCode (f.natDegree+1) a = f := by
  let n := f.natDegree
  refine ⟨encodePoly (n+1) f, ?_, encodePoly_lt _ _, ?_⟩
  · have hc : f.coeff n = 1 := hf.coeff_natDegree
    rw [encodePoly, if_pos hc]
    change 2^n ≤ encodePoly n f + 2^n
    omega
  · apply polyCode_encode
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_self n)

end
end OPL144
