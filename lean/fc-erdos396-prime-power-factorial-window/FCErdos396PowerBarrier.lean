/- UNCOMPILED: original FC EP396 witness consumer. -/
import FCErdos396Blocks

open Nat

namespace FCErdos396Blocks

/-- Exactly the predicate in the original FC quantified witness. -/
def IsWitness (k n : ℕ) : Prop := descFactorial n (k+1) ∣ centralBinom n

/-- A true witness contains no zero factor. -/
theorem witness_positive (k n : ℕ) (hw : IsWitness k n) : k < n := by
  by_contra hn
  have hzero : descFactorial n (k+1)=0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  unfold IsWitness at hw
  rw [hzero] at hw
  exact (Nat.centralBinom_ne_zero n) (Nat.eq_zero_of_zero_dvd hw)

/-- Elementary native factor inclusion; existing prior
    jdehorty/erdos396 Main.lean private factor_dvd_descFactorial. -/
theorem term_dvd_descFactorial (n k j : ℕ) (h : j ≤ k) :
    n-j ∣ descFactorial n (k+1) := by
  induction k with
  | zero =>
    have hj : j=0 := by omega
    simp [hj]
  | succ k ih =>
    rw [descFactorial_succ]
    by_cases hj : j ≤ k
    · exact (ih hj).trans (dvd_mul_left _ _)
    · have he : j=k+1 := by omega
      rw [he]
      exact dvd_mul_right _ _

/-- Exact valuation of the retained block term and general digit-block
    supply. No assumption that a is the full valuation of that term. -/
theorem witness_power_split_demand (p a b j k : ℕ) [Fact p.Prime]
    (hb : 0 < b) (hj : j ≤ k) (hshift : 2*j < p^a)
    (hw : IsWitness k (p^a*b+j)) :
    a + padicValNat p b ≤ supply p b + supply p j := by
  have hpp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hd : p^a*b ∣ centralBinom (p^a*b+j) := by
    have h := (term_dvd_descFactorial (p^a*b+j) k j hj).trans hw
    simpa using h
  have hpow : p ^ padicValNat p (p^a*b) ∣
      centralBinom (p^a*b+j) := pow_padicValNat_dvd.trans hd
  have hle := (padicValNat_dvd_iff_le (centralBinom_ne_zero (p^a*b+j))).mp hpow
  change padicValNat p (p^a*b) ≤ supply p (p^a*b+j) at hle
  rw [padicValNat.mul (pow_ne_zero _ hpp.ne') hb.ne',
    padicValNat.prime_pow, supply_prime_power_split p a b j hshift] at hle
  exact hle

/-- An explicit upper bound on the high prime-power demand, valid even
    for a small prime provided that the low digit block cannot overflow. -/
theorem witness_power_block_bound (p a b j k : ℕ) [Fact p.Prime]
    (hb : 0 < b) (hj : j ≤ k) (hshift : 2*j < p^a)
    (hw : IsWitness k (p^a*b+j)) :
    p ^ (a + (a + padicValNat p b - supply p j)) ≤ 2*(p^a*b) := by
  have hp := witness_power_split_demand p a b j k hb hj hshift hw
  have hlog := supply_le_log p b
  have hle : a + padicValNat p b - supply p j ≤ Nat.log p (2*b) := by omega
  have hpow := Nat.pow_le_of_le_log (show 2*b ≠ 0 from by omega) hle
  calc
    _ = p^a * p^(a+padicValNat p b-supply p j) := by rw [pow_add]
    _ ≤ p^a*(2*b) := Nat.mul_le_mul_left _ hpow
    _ = 2*(p^a*b) := by ring

/-- Stronger than the ordinary large-prime barrier: every power
    p^a dividing a witnessed block term is bounded with its valuation. -/
theorem witness_large_prime_power_bound (p a b j k : ℕ) [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hj : j ≤ k) (hlarge : 2*k < p)
    (hw : IsWitness k (p^a*b+j)) :
    p^(a+a) ≤ 2*(p^a*b) := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpa : p ≤ p^a := by
    simpa using (Nat.pow_le_pow_right hp (show 1 ≤ a from by omega))
  have hsmall : 2*j < p := by omega
  have hshift : 2*j < p^a := hsmall.trans_le hpa
  have H := witness_power_block_bound p a b j k hb hj hshift hw
  rw [supply_zero_of_small p j hsmall, Nat.sub_zero] at H
  exact (Nat.pow_le_pow_right hp (show a+a ≤ a+(a+padicValNat p b) from by omega)).trans H

/-- If the prime is odd, cancellation and parity sharpen the bound
    by one additional copy of the dividing prime power. -/
theorem witness_large_odd_prime_power_bound (p a b j k : ℕ) [Fact p.Prime]
    (ha : 0 < a) (hb : 0 < b) (hj : j ≤ k) (hlarge : 2*k < p)
    (hodd : p % 2 = 1) (hw : IsWitness k (p^a*b+j)) :
    p^(a+a)+p^a ≤ 2*(p^a*b) := by
  have H := witness_large_prime_power_bound p a b j k ha hb hj hlarge hw
  rw [pow_add] at H
  have hp0 : 0 < p^a := pow_pos (Fact.out : Nat.Prime p).pos _
  have H' : p^a * p^a ≤ p^a * (2*b) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using H
  have Hl : p^a ≤ 2*b := Nat.le_of_mul_le_mul_left H' hp0
  have Hmod : p^a % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
  have Hs : p^a + 1 ≤ 2*b := by omega
  calc
    _ = p^a*(p^a+1) := by rw [pow_add, Nat.mul_add, Nat.mul_one]
    _ ≤ p^a*(2*b) := Nat.mul_le_mul_left _ Hs
    _ = 2*(p^a*b) := by ring

end FCErdos396Blocks
