import OPL144Quotient
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod

namespace OPL144
open Polynomial
noncomputable section

theorem remBits_sound {d q : Nat} (hq : 2^d ≤ q) (hq' : q < 2^(d+1))
    (k a : Nat) (ha : a < 2^(d+k+1)) :
    remBits q d k a < 2^d ∧
    qCode d q (remBits q d k a) =
      AdjoinRoot.mk (Modulus d q) (polyCode (d+k+1) a) := by
  induction k generalizing a with
  | zero =>
      simp only [Nat.add_zero, remBits] at ha ⊢
      by_cases ht : a.testBit d = true
      · have hl := xor_cancel_top (Nat.ge_two_pow_of_testBit ht) ha hq hq'
        rw [if_pos ht]
        refine ⟨hl, ?_⟩
        unfold qCode
        rw [← polyCode_weaken (by omega : d ≤ d+1) hl, polyCode_xor, map_add]
        change _ + AdjoinRoot.mk (Modulus d q) (Modulus d q) = _
        rw [AdjoinRoot.mk_self, add_zero]
      · have hf : a.testBit d = false := by cases h : a.testBit d <;> simp_all
        have hl := top_false_lower ha hf
        rw [if_neg ht]
        exact ⟨hl, congrArg (AdjoinRoot.mk (Modulus d q))
          (polyCode_weaken (by omega : d≤d+1) hl).symm⟩
  | succ k ih =>
      let e := d+(k+1)
      let r := q * 2^(k+1)
      have hrl : 2^e ≤ r := by
        dsimp [e,r]
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_right _ hq
      have hru : r < 2^(e+1) := by
        dsimp [e,r]
        rw [show d+(k+1)+1 = (d+1)+(k+1) by omega, Nat.pow_add 2 (d+1) (k+1)]
        exact Nat.mul_lt_mul_of_pos_right hq' (Nat.two_pow_pos _)
      have hx : polyCode (e+1) r = X^(k+1) * Modulus d q := by
        dsimp [e,r,Modulus]
        rw [show d+(k+1)+1 = (d+1)+(k+1) by omega]
        exact polyCode_shift (d+1) (k+1) q
      let a' := if a.testBit e then Nat.xor a r else a
      have ha' : a' < 2^e := by
        dsimp [a']
        by_cases ht : a.testBit e = true
        · rw [if_pos ht]
          exact xor_cancel_top (Nat.ge_two_pow_of_testBit ht) ha hrl hru
        · rw [if_neg ht]
          exact top_false_lower ha (by cases h : a.testBit e <;> simp_all)
      have heq : AdjoinRoot.mk (Modulus d q) (polyCode (e+1) a') =
          AdjoinRoot.mk (Modulus d q) (polyCode (e+1) a) := by
        dsimp [a']
        by_cases ht : a.testBit e = true
        · rw [if_pos ht]
          rw [show polyCode (e+1) (a ^^^ r) = polyCode (e+1) a + polyCode (e+1) r from by
            simpa only [Nat.xor_eq] using polyCode_xor (e+1) a r]
          rw [map_add, hx, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]
        · rw [if_neg ht]
      have hrec := ih a' (by simpa [e, Nat.add_assoc] using ha')
      have hh : polyCode (d+k+1) a' = polyCode (e+1) a' := by
        rw [show d+k+1=e by dsimp [e]; omega]
        exact (polyCode_weaken (by omega : e≤e+1) ha').symm
      change remBits q d k a' < 2^d ∧ _ = _
      exact ⟨hrec.1, hrec.2.trans ((congrArg (AdjoinRoot.mk (Modulus d q)) hh).trans heq)⟩

theorem dvd_forces_remBits_zero {d q m p : Nat}
    (hq : 2^d ≤ q) (hq' : q < 2^(d+1)) (hd : d ≤ m)
    (hp' : p < 2^(m+1))
    (hdiv : Modulus d q ∣ Modulus m p) : remBits q d (m-d) p = 0 := by
  have hwidth : d+(m-d)+1=m+1 := by omega
  have hr := remBits_sound hq hq' (m-d) p (by rwa [hwidth])
  have hm : AdjoinRoot.mk (Modulus d q) (Modulus m p)=0 :=
    AdjoinRoot.mk_eq_zero.mpr hdiv
  apply qCode_inj hq hq' hr.1 (Nat.two_pow_pos _)
  rw [qCode_zero, hr.2, hwidth]
  exact hm

theorem irreducible_from_check {m p : Nat}
    (hm : 0<m) (hp : 2^m ≤ p) (hp' : p<2^(m+1))
    (hcheck : irreducibleCheck m p = true) : Irreducible (Modulus m p) := by
  have hpM := (polyCode_monic_degree hp hp').1
  have hpD := (polyCode_monic_degree hp hp').2
  have hp1 : Modulus m p ≠ 1 := by
    intro he
    rw [show polyCode (m+1) p = 1 from he, natDegree_one] at hpD
    omega
  apply (hpM.irreducible_iff_lt_natDegree_lt hp1).mpr
  intro f hf hdvd hdiv
  change f.natDegree ∈ Finset.Ioc 0 ((polyCode (m+1) p).natDegree / 2) at hdvd
  rw [Finset.mem_Ioc, hpD] at hdvd
  obtain ⟨q, hq, hq', heq⟩ := monic_has_code hf
  let d := f.natDegree
  let tail := q - 2^d
  have ht : tail < 2^d := by
    dsimp [tail,d]
    rw [Nat.pow_succ] at hq'
    omega
  have hqeq : q = 2^d + tail := by
    dsimp [tail,d]
    omega
  unfold irreducibleCheck at hcheck
  have h1 := List.all_eq_true.mp hcheck (d-1) (List.mem_range.mpr (by omega))
  have hpred : d-1+1=d := by omega
  simp only [hpred] at h1
  have h2 := List.all_eq_true.mp h1 tail (List.mem_range.mpr ht)
  rw [← hqeq] at h2
  have hzero : remBits q d (m-d) p = 0 :=
    dvd_forces_remBits_zero hq hq' (by omega) hp' (by change polyCode (d+1) q ∣ Modulus m p; rw [heq]; exact hdiv)
  simp [hzero] at h2

end
end OPL144
