import P113BinaryDeck

namespace P113Binary

/-- The two-step Pascal relation, using only native natural binomial counts. -/
theorem choose_double_step (n k : ℕ) :
    (n+2).choose (k+2) =
      n.choose (k+2) + 2*n.choose (k+1) + n.choose k := by
  have h₁ : (n+2).choose (k+2) = (n+1).choose (k+1) + (n+1).choose (k+2) := Nat.choose_succ_succ' (n+1) (k+1)
  have h₂ : (n+1).choose (k+2) = n.choose (k+1) + n.choose (k+2) := Nat.choose_succ_succ' n (k+1)
  have h₃ : (n+1).choose (k+1) = n.choose k + n.choose (k+1) := Nat.choose_succ_succ' n k
  omega

/-- Binary Lucas scaling without importing polynomial machinery. -/
theorem choose_parity_double (n : ℕ) : ∀ k : ℕ,
    (2*n).choose (2*k) % 2 = n.choose k % 2 ∧
    (2*n).choose (2*k+1) % 2 = 0 := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp [Nat.mul_succ]
  | succ n ih =>
    intro k
    constructor
    · cases k with
      | zero => simp
      | succ k =>
        rw [show 2*(n+1) = 2*n+2 by omega,
          show 2*(k+1) = 2*k+2 by omega, choose_double_step, Nat.choose_succ_succ']
        have h₁ := (ih (k+1)).1
        rw [show 2*(k+1) = 2*k+2 by omega] at h₁
        have h₂ := (ih k).1
        omega
    · cases k with
      | zero => simp <;> omega
      | succ k =>
        rw [show 2*(n+1) = 2*n+2 by omega,
          show 2*(k+1)+1 = (2*k+1)+2 by omega, choose_double_step]
        have h₁ := (ih (k+1)).2
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega] at h₁
        have h₂ := (ih k).2
        omega

theorem choose_parity_pow (r n k : ℕ) :
    (2^r*n).choose (2^r*k) % 2 = n.choose k % 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Nat.pow_succ', Nat.mul_assoc]
    rw [(choose_parity_double (2^r*n) (2^r*k)).1, ih]

/-- Every nonzero degree cutoff forces the complete lower binary valuation. -/
theorem power_dvd_len {k : ℕ} {w : List Bool} (hw : SymWord k w) (r : ℕ)
    (hr : 2^r ≤ k) : 2^(r+1) ∣ w.length := by
  induction r with
  | zero => simpa using even_choose_succ hw 0 (by simpa using hr)
  | succ r ih =>
    have hprev : 2^r ≤ k := by
      rw [Nat.pow_succ] at hr
      omega
    obtain ⟨a, ha⟩ := ih hprev
    have hp : 0 < 2^(r+1) := Nat.two_pow_pos _
    have he : 2 ∣ w.length.choose (2^(r+1)) := by
      have h := even_choose_succ hw (2^(r+1)-1) (by omega)
      rwa [show 2^(r+1)-1+1 = 2^(r+1) by omega] at h
    have hm := Nat.mod_eq_zero_of_dvd he
    rw [ha] at hm
    have hs := choose_parity_pow (r+1) a 1
    simp only [Nat.mul_one, Nat.choose_one_right] at hs
    have ha2 : a % 2 = 0 := hs.symm.trans hm
    obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero ha2
    refine ⟨b, ?_⟩
    calc
      w.length = 2^(r+1)*a := ha
      _ = 2^(r+1)*(2*b) := by rw [hb]
      _ = 2^((r+1)+1)*b := by rw [Nat.pow_succ (2:ℕ) (r+1), Nat.mul_assoc]

end P113Binary
