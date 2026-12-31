/- UNCOMPILED: exact digit-block split for central binomial valuations.
   EP396. Reuse Mathlib Legendre/Kummer; no prime enumeration. -/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

open Nat

namespace FCErdos396Blocks

def supply (p n : ℕ) : ℕ := padicValNat p (centralBinom n)
def ds (p n : ℕ) : ℕ := (p.digits n).sum

/-- Splitting at a full base-p digit boundary adds the digit sums. -/
theorem digit_sum_block (p a b j : ℕ) (hp : 1 < p) (hj : j < p ^ a) :
    ds p (p ^ a * b + j) = ds p b + ds p j := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [ds]
  have hlen : (p.digits j).length ≤ a := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · rw [Nat.length_digits p j hp hj0]
      exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow hp hj0).mpr hj)
  have hlen' : (p.digits j).length + (a - (p.digits j).length) = a :=
    Nat.add_sub_of_le hlen
  have h := Nat.digits_append_zeroes_append_digits (b := p)
    (k := a - (p.digits j).length) (m := b) (n := j)
    hp (Nat.pos_of_ne_zero hb)
  rw [hlen'] at h
  have hs := congrArg List.sum h
  simpa [ds, List.sum_append_nat, List.sum_replicate, Nat.add_comm] using hs.symm

/-- Untruncated version of Kummer's digit-sum equation, proved directly
    from Legendre and the exact factorial identity. -/
theorem supply_digit_balance (p n : ℕ) [Fact p.Prime] :
    (p - 1) * supply p n + ds p (2 * n) = ds p n + ds p n := by
  have hF : centralBinom n * n.factorial * n.factorial = (2*n).factorial := by
    simpa [centralBinom, show 2*n-n=n from by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega))
  have hV := congrArg (padicValNat p) hF
  rw [padicValNat.mul (mul_ne_zero (centralBinom_ne_zero n) (factorial_ne_zero n))
    (factorial_ne_zero n),
    padicValNat.mul (centralBinom_ne_zero n) (factorial_ne_zero n)] at hV
  have hW := congrArg (fun x : ℕ => (p-1)*x) hV
  simp only [Nat.mul_add, sub_one_mul_padicValNat_factorial] at hW
  have h₁ := Nat.digit_sum_le p n
  have h₂ := Nat.digit_sum_le p (2*n)
  unfold supply ds
  omega

/-- The low block may itself contain carries: keep its exact supply.
    Guard 2j < p^a excludes only a carry out of this block. -/
theorem supply_prime_power_split (p a b j : ℕ) [Fact p.Prime]
    (h : 2*j < p^a) :
    supply p (p^a*b+j) = supply p b + supply p j := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have h₁ := digit_sum_block p a b j hp (by omega)
  have h₂ := digit_sum_block p a (2*b) (2*j) hp h
  have h₃ := supply_digit_balance p (p^a*b+j)
  rw [show 2*(p^a*b+j)=p^a*(2*b)+2*j from by ring, h₁, h₂] at h₃
  have hb := supply_digit_balance p b
  have hj := supply_digit_balance p j
  apply Nat.mul_left_cancel (show 0 < p-1 from by omega)
  rw [Nat.mul_add]
  omega

/-- At most one carry per base position, using the actual native
    finite Kummer count, not the size of the binomial coefficient. -/
theorem supply_le_log (p n : ℕ) [Fact p.Prime] :
    supply p n ≤ Nat.log p (2*n) := by
  unfold supply centralBinom
  rw [padicValNat_choose (p := p) (k := n) (n := 2*n)
    (b := Nat.log p (2*n)+1) (by omega) (by omega)]
  calc
    _ ≤ (Finset.Ico 1 (Nat.log p (2*n)+1)).card := Finset.card_filter_le _ _
    _ = Nat.log p (2*n) := by simp

theorem supply_zero_of_small (p j : ℕ) [Fact p.Prime] (h : 2*j < p) :
    supply p j = 0 := by
  have hh := supply_le_log p j
  rw [Nat.log_of_lt h] at hh
  omega

end FCErdos396Blocks
