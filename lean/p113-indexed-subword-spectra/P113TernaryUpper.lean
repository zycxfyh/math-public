import P113TernaryWindows

namespace P113Ternary

theorem small14 (f : ℕ → ℤ)
    (hn : ∀ i, i < 14 → 0 ≤ f i ∧ f i < 8)
    (h8 : ∀ i,i+8≤14 → block f i 8%8=0)
    (h12 : ∀ i,i+12≤14 → block f i 12%8=0)
    (ht10 : t10Support f 2%8=0) : block f 0 14%2=0 := by
  have p8 := window_period f 8 14 hn h8
  have p12 := window_period f 12 14 hn h12
  have e0 := p8 0 (by decide)
  have e1 := p8 1 (by decide)
  have e2 := p8 2 (by decide)
  have e3 := p8 3 (by decide)
  have e4 := p8 4 (by decide)
  have e5 := p8 5 (by decide)
  have d0 := p12 0 (by decide)
  have d1 := p12 1 (by decide)
  have hS := initial_four_zero (by decide : 12≤14) h8 h12
  have hW := h8 0 (by decide)
  simp [block,t10Support] at hS hW ht10 ⊢
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 d0 d1
  omega

theorem small15 (f : ℕ → ℤ)
    (hn : ∀ i, i < 15 → 0 ≤ f i ∧ f i < 8)
    (h8 : ∀ i,i+8≤15 → block f i 8%8=0)
    (h12 : ∀ i,i+12≤15 → block f i 12%8=0)
    (ht15 : t15Support f 0%8=0) : block f 0 15%2=0 := by
  have p8 := window_period f 8 15 hn h8
  have p12 := window_period f 12 15 hn h12
  have e0 := p8 0 (by decide)
  have e1 := p8 1 (by decide)
  have e2 := p8 2 (by decide)
  have e3 := p8 3 (by decide)
  have e4 := p8 4 (by decide)
  have e5 := p8 5 (by decide)
  have e6 := p8 6 (by decide)
  have d0 := p12 0 (by decide)
  have d1 := p12 1 (by decide)
  have d2 := p12 2 (by decide)
  have hS := initial_four_zero (by decide : 12≤15) h8 h12
  have hW := h8 0 (by decide)
  simp [block,t15Support] at hS hW ht15 ⊢
  simp only [Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 d0 d1 d2
  omega

theorem t15_excluded_residue {f : ℕ → ℤ} {r : ℕ}
    (hp : Period f 4 r) (h0 : block f 0 4%8=0)
    (ht : ∀ i,i+15≤r → t15Support f i%8=0)
    (i : ℕ) (hi : i+15≤r) : f (i+3)%2=0 := by
  have h := ht i hi
  have a4 := hp i (by omega)
  have b4 := hp (i+1) (by omega)
  have c4 := hp (i+2) (by omega)
  have a8 := hp (i+4) (by omega)
  have b8 := hp (i+5) (by omega)
  have c8 := hp (i+6) (by omega)
  have a12 := hp (i+8) (by omega)
  have b12 := hp (i+9) (by omega)
  have c12 := hp (i+10) (by omega)
  have hS := four_block_zero hp h0 i (by omega)
  change (f i+(f (i+1)+(f (i+2)+(f (i+3)+0))))%8=0 at hS
  unfold t15Support at h
  simp only [a4,b4,c4,a8,b8,c8,a12,b12,c12] at h
  omega

theorem normalized_observation_even {r : ℕ} {f : ℕ → ℤ} (hr : 14 ≤ r)
    (hn : ∀ i,i<r → 0 ≤ f i ∧ f i<8)
    (hobs : Observes r f) : block f 0 r%2=0 := by
  obtain ⟨h8,h12,h10,h15⟩ := observed_blocks hobs
  by_cases hr14 : r=14
  · subst r
    exact small14 f hn h8 h12 (h10 2 (by decide))
  by_cases hr15 : r=15
  · subst r
    exact small15 f hn h8 h12 (h15 0 (by decide))
  have hr16 : 16≤r := by omega
  have hp := four_period hr16 (window_period f 8 r hn h8) (window_period f 12 r hn h12)
  have h0 := initial_four_zero (by omega : 12≤r) h8 h12
  have hrem := period_total_remainder hp h0
  by_cases h16 : r=16
  · subst r
    simpa [block] using hrem
  by_cases h17 : r=17
  · subst r
    have h := t15_excluded_residue hp h0 h15 1 (by decide)
    have h' := hp 0 (by decide)
    change f 4%2=0 at h
    change f 4=f 0 at h'
    rw [h'] at h
    change block f 0 17%2 = (f 0+0)%2 at hrem
    omega
  have h18 : 18 ≤ r := by omega
  have hEven : ∀ j,j<4 → f j%2=0 := by
    intro j hj
    by_cases he : j=3
    · subst j
      exact t15_excluded_residue hp h0 h15 0 (by omega)
    have h := t15_excluded_residue hp h0 h15 (j+1) (by omega)
    rw [show j+1+3=j+4 by omega,hp j (by omega)] at h
    exact h
  have e0 := hEven 0 (by decide)
  have e1 := hEven 1 (by decide)
  have e2 := hEven 2 (by decide)
  have hcase : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  rcases hcase with h|h|h|h <;> rw [h] at hrem <;> simp [block] at hrem <;> omega

def residue (f : ℕ → ℤ) (i : ℕ) : ℤ := f i%8

theorem occupied_residue (f : ℕ → ℤ) (i : ℕ) (w : List Letter) :
    occupiedSum (residue f) i w%8=occupiedSum f i w%8 := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [occupiedSum,residue] <;> have h := ih (i+1) <;> omega

theorem block_residue (f : ℕ → ℤ) (i n : ℕ) :
    block (residue f) i n%2=block f i n%2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [block,residue]
    have h := ih (i+1)
    omega

/-- Literal original support-weight observation implication (mod 8).
Not an abstract formalization of the original universal algebra or its terms. -/
theorem native_observation_even {r : ℕ} {f : ℕ → ℤ} (hr : 14≤r)
    (h : ∀ w : List Letter, w.length=r →
      (∀ p : List Letter,p.length≤3 →
        (w.sublistsLen p.length).count p =
        ((flip w).sublistsLen p.length).count p) →
      occupiedSum f 0 w%8=0) : block f 0 r%2=0 := by
  have hp : Observes r (residue f) := by
    intro w hw hs
    rw [occupied_residue]
    exact h w hw ((sym_native_iff 3 w).mp hs)
  have hb : ∀ i,i<r → 0 ≤ residue f i ∧ residue f i<8 := by
    intro i hi
    unfold residue
    omega
  have h' := normalized_observation_even hr hb hp
  rw [block_residue] at h'
  exact h'

#print axioms native_observation_even
end P113Ternary
