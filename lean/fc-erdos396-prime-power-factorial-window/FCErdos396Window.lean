/- UNCOMPILED: exact entire descending-factorial demand in one
   prime-power neighborhood. This is a p-local statement, not EP396. -/
import FCErdos396PowerBarrier

open Nat
namespace FCErdos396Blocks

private theorem val_exact_of_dvd (p v x : ℕ) [Fact p.Prime]
    (hx : x ≠ 0) (hlo : p^v ∣ x) (hhi : ¬ p^(v+1) ∣ x) :
    padicValNat p x = v := by
  have h₁ := (padicValNat_dvd_iff_le hx).mp hlo
  have h₂ : ¬ v+1 ≤ padicValNat p x :=
    fun h => hhi ((padicValNat_dvd_iff_le hx).mpr h)
  omega

/-- At a distance smaller than p^a from a multiple of p^a, adding a
    positive offset preserves its valuation. -/
theorem valuation_shift_add (p a m d : ℕ) [Fact p.Prime]
    (hm : p^a ∣ m) (hd : 0 < d) (hpow : d < p^a) :
    padicValNat p (m+d) = padicValNat p d := by
  let v := padicValNat p d
  have hv : v < a := (padicValNat_le_nat_log d).trans_lt
    (Nat.log_lt_of_lt_pow hd.ne' hpow)
  have hm₁ : p^(v+1) ∣ m := (pow_dvd_pow p (by omega : v+1≤a)).trans hm
  have hm₀ : p^v ∣ m := (pow_dvd_pow p (by omega : v≤a)).trans hm
  apply val_exact_of_dvd p v (m+d) (by omega)
  · exact (Nat.dvd_add_iff_right hm₀).mp pow_padicValNat_dvd
  · intro h
    exact (pow_succ_padicValNat_not_dvd hd.ne')
      ((Nat.dvd_add_iff_right hm₁).mpr h)

/-- Same statement below the block center. The strict positive
    result is essential because the native valuation of zero is zero. -/
theorem valuation_shift_sub (p a m d : ℕ) [Fact p.Prime]
    (hm : p^a ∣ m) (hd : 0 < d) (hpow : d < p^a) (hdm : d < m) :
    padicValNat p (m-d) = padicValNat p d := by
  let v := padicValNat p d
  have hv : v < a := (padicValNat_le_nat_log d).trans_lt
    (Nat.log_lt_of_lt_pow hd.ne' hpow)
  have hm₁ : p^(v+1) ∣ m := (pow_dvd_pow p (by omega : v+1≤a)).trans hm
  have hm₀ : p^v ∣ m := (pow_dvd_pow p (by omega : v≤a)).trans hm
  apply val_exact_of_dvd p v (m-d) (by omega)
  · exact (Nat.dvd_sub_iff_right (le_of_lt hdm) hm₀).mpr pow_padicValNat_dvd
  · intro h
    exact (pow_succ_padicValNat_not_dvd hd.ne')
      ((Nat.dvd_sub_iff_right (le_of_lt hdm) hm₁).mp h)

/-- Upper half consists of m+1 through m+j. -/
theorem valuation_above (p a m j : ℕ) [Fact p.Prime]
    (hm : p^a ∣ m) (hj : j < p^a) :
    padicValNat p ((m+j).descFactorial j) = padicValNat p j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ, Nat.factorial_succ,
      padicValNat.mul (by omega : m+j+1 ≠ 0)
        (Nat.descFactorial_pos.mpr (by omega : j ≤ m+j)).ne',
      padicValNat.mul (Nat.succ_ne_zero j) (Nat.factorial_ne_zero j)]
    have h := valuation_shift_add p a m (j+1) hm (by omega) (by omega)
    have h' : padicValNat p (m+j+1) = padicValNat p (j+1) := by
      simpa only [Nat.add_succ] using h
    rw [h', ih (by omega)]

/-- Lower half consists of m−1 through m−d. -/
theorem valuation_below (p a m d : ℕ) [Fact p.Prime]
    (hm : p^a ∣ m) (hd : d < p^a) (hdm : d < m) :
    padicValNat p ((m-1).descFactorial d) = padicValNat p d.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      padicValNat.mul (by omega : m-1-d ≠ 0)
        (Nat.descFactorial_pos.mpr (by omega : d ≤ m-1)).ne',
      padicValNat.mul (Nat.succ_ne_zero d) (Nat.factorial_ne_zero d)]
    rw [show m-1-d=m-(d+1) from by omega,
      valuation_shift_sub p a m (d+1) hm (by omega) (by omega) (by omega),
      ih (by omega) (by omega)]

/-- Exact original descending-factorial valuation. Explicit n>k guard
    precludes its zero convention; k < p^a puts all other offsets below
    the block modulus. The center need not have valuation exactly a. -/
theorem window_demand (p a b j k : ℕ) [Fact p.Prime]
    (hb : 0 < b) (hj : j ≤ k) (hk : k < p^a)
    (hn : k < p^a*b+j) :
    padicValNat p ((p^a*b+j).descFactorial (k+1)) =
      a+padicValNat p b+padicValNat p j.factorial+
        padicValNat p (k-j).factorial := by
  let m := p^a*b
  have hmpos : 0 < m := Nat.mul_pos (pow_pos (Fact.out : Nat.Prime p).pos _) hb
  have hm : p^a ∣ m := Nat.dvd_mul_right _ _
  have hjp : j < p^a := hj.trans_lt hk
  have hkp : k-j < p^a := (Nat.sub_le _ _).trans_lt hk
  have hkm : k-j < m := by change k < m+j at hn; omega
  change padicValNat p ((m+j).descFactorial (k+1)) = _
  have hsplit := Nat.descFactorial_mul_descFactorial
    (n := m+j) (k := j) (m := k+1) (by omega)
  rw [Nat.add_sub_cancel, show k+1-j=(k-j)+1 from by omega] at hsplit
  have hcenter : m.descFactorial ((k-j)+1) =
      m*((m-1).descFactorial (k-j)) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ m from by omega)] using
      Nat.succ_descFactorial_succ (m-1) (k-j)
  have hmval : padicValNat p m = a + padicValNat p b := by
    dsimp [m]
    rw [padicValNat.mul (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero) hb.ne',
      padicValNat.prime_pow]
  rw [← hsplit, hcenter,
    padicValNat.mul (mul_ne_zero hmpos.ne'
      (Nat.descFactorial_pos.mpr (by omega : k-j≤m-1)).ne')
      (Nat.descFactorial_pos.mpr (by omega : j≤m+j)).ne',
    padicValNat.mul hmpos.ne' (Nat.descFactorial_pos.mpr (by omega : k-j≤m-1)).ne',
    hmval, valuation_above p a m j hm hjp, valuation_below p a m (k-j) hm hkp hkm]
  omega

/-- Exact valuation comparison imposed by the literal EP396 witness,
    keeping both factorial demands and both digit-block supplies. -/
theorem witness_full_window_demand (p a b j k : ℕ) [Fact p.Prime]
    (hb : 0 < b) (hj : j ≤ k) (hk : k < p^a) (hshift : 2*j < p^a)
    (hw : IsWitness k (p^a*b+j)) :
    a+padicValNat p b+padicValNat p j.factorial+
        padicValNat p (k-j).factorial ≤ supply p b+supply p j := by
  have hn := witness_positive k (p^a*b+j) hw
  have hdiv : p^padicValNat p ((p^a*b+j).descFactorial (k+1)) ∣
      centralBinom (p^a*b+j) := pow_padicValNat_dvd.trans hw
  have hle := (padicValNat_dvd_iff_le (centralBinom_ne_zero (p^a*b+j))).mp hdiv
  change padicValNat p ((p^a*b+j).descFactorial (k+1)) ≤ supply p (p^a*b+j) at hle
  rw [window_demand p a b j k hb hj hk hn, supply_prime_power_split p a b j hshift] at hle
  exact hle

end FCErdos396Blocks
