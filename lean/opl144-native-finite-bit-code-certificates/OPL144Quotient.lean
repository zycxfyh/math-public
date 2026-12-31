import OPL144Polynomial
import Mathlib.RingTheory.AdjoinRoot

namespace OPL144
open Polynomial

noncomputable section

abbrev Modulus (m p : Nat) : Poly := polyCode (m+1) p
abbrev QuotientRing (m p : Nat) := AdjoinRoot (Modulus m p)

def qCode (m p a : Nat) : QuotientRing m p := AdjoinRoot.mk _ (polyCode m a)

theorem qCode_xor (m p a b : Nat) :
    qCode m p (Nat.xor a b) = qCode m p a + qCode m p b := by
  unfold qCode
  rw [polyCode_xor, map_add]

@[simp] theorem qCode_zero (m p : Nat) : qCode m p 0 = 0 := by
  simp [qCode]

theorem qCode_inj {m p a b : Nat} (hp : 2^m ≤ p) (hp' : p < 2^(m+1))
    (ha : a < 2^m) (hb : b < 2^m) (h : qCode m p a = qCode m p b) : a=b := by
  have hm := (polyCode_monic_degree hp hp').1
  have hd : (Modulus m p).degree = m := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, (polyCode_monic_degree hp hp').2]
  have hh := congrArg (AdjoinRoot.modByMonicHom hm) h
  unfold qCode at hh
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff hm).mpr (by rw [hd]; exact polyCode_degree m a),
    (Polynomial.modByMonic_eq_self_iff hm).mpr (by rw [hd]; exact polyCode_degree m b)] at hh
  exact polyCode_inj ha hb hh

theorem xor_cancel_top {d a b : Nat}
    (ha : 2^d ≤ a) (ha' : a < 2^(d+1))
    (hb : 2^d ≤ b) (hb' : b < 2^(d+1)) :
    Nat.xor a b < 2^d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.xor_eq, Nat.testBit_xor]
  by_cases he : i=d
  · subst i
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ha ha',
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hb hb']
    decide
  · have hle : 2^(d+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' hle)]
    decide

theorem top_false_lower {d a : Nat} (ha : a < 2^(d+1))
    (ht : a.testBit d = false) : a < 2^d := by
  by_contra hh
  have he := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) ha
  rw [ht] at he
  contradiction

theorem shiftReduce_lt {m p a : Nat}
    (hp : 2^m ≤ p) (hp' : p < 2^(m+1)) (ha : a < 2^m) :
    shiftReduce m p a < 2^m := by
  unfold shiftReduce
  by_cases h : a*2 < 2^m
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    apply xor_cancel_top (by omega) _ hp hp'
    rw [Nat.pow_succ]
    omega

theorem qCode_shiftReduce {m p a : Nat}
    (hp : 2^m ≤ p) (hp' : p < 2^(m+1)) (ha : a < 2^m) :
    qCode m p (shiftReduce m p a) =
      AdjoinRoot.root (Modulus m p) * qCode m p a := by
  have hsmall := shiftReduce_lt hp hp' ha
  have hshift : polyCode (m+1) (a*2) = X * polyCode m a := by
    simpa using polyCode_shift m 1 a
  have heq : AdjoinRoot.mk (Modulus m p) (polyCode (m+1) (shiftReduce m p a)) =
      AdjoinRoot.mk (Modulus m p) (polyCode (m+1) (a*2)) := by
    unfold shiftReduce
    split
    · rfl
    · rw [polyCode_xor, map_add]
      change _ + AdjoinRoot.mk (Modulus m p) (Modulus m p) = _
      rw [AdjoinRoot.mk_self, add_zero]
  rw [polyCode_weaken (by omega : m≤m+1) hsmall, hshift, map_mul, AdjoinRoot.mk_X] at heq
  exact heq

theorem mulBits_lt {m p : Nat} (hp : 2^m ≤ p) (hp' : p < 2^(m+1))
    (k a b : Nat) (ha : a < 2^m) :
    mulBits m p k a b < 2^m := by
  induction k generalizing a b with
  | zero => simp [mulBits, Nat.two_pow_pos]
  | succ k ih =>
      rw [mulBits]
      apply Nat.xor_lt_two_pow
      · split
        · exact ha
        · exact Nat.two_pow_pos _
      · exact ih _ _ (shiftReduce_lt hp hp' ha)

theorem qCode_mulBits {m p : Nat} (hp : 2^m ≤ p) (hp' : p < 2^(m+1))
    (k a b : Nat) (ha : a < 2^m) :
    qCode m p (mulBits m p k a b) =
      qCode m p a * AdjoinRoot.mk (Modulus m p) (polyCode k b) := by
  induction k generalizing a b with
  | zero => simp [mulBits]
  | succ k ih =>
      rw [mulBits, qCode_xor, ih _ _ (shiftReduce_lt hp hp' ha),
        qCode_shiftReduce hp hp' ha, polyCode_split, map_add, map_mul, AdjoinRoot.mk_X]
      by_cases hb : b%2=1
      · simp only [hb, if_pos, Polynomial.C_1, map_one, mul_add, mul_one]
        ac_rfl
      · simp only [hb, if_false, qCode_zero, Polynomial.C_0, map_zero, zero_add]
        ac_rfl

theorem qCode_mulCode {m p a b : Nat} (hp : 2^m ≤ p) (hp' : p < 2^(m+1))
    (ha : a < 2^m) :
    qCode m p (mulCode m p a b) = qCode m p a * qCode m p b :=
  qCode_mulBits hp hp' m a b ha

end
end OPL144
