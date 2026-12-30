import P113SmallDeck

namespace P113Ternary

theorem block_even_of_coefficients (f : ℕ → ℤ) (i n : ℕ)
    (h : ∀ j,i≤j → j<i+n → f j%2=0) : block f i n%2=0 := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    have h₀ := h i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hlt => h j (by omega) (by omega))
    change (f i+block f (i+1) n)%2=0
    omega

/-- A.10's total coefficient obstruction at k=1: all arities ≥2,
already using only four-residue observations. -/
theorem order_one_total_even {r : ℕ} {f : ℕ → ℤ} (hr : 2≤r)
    (h : ObservesAt 1 4 r f) : block f 0 r%2=0 := by
  obtain ⟨hp,hg⟩ := pair_observations1 h
  have h0 := hp 0 (by omega)
  by_cases htwo : r=2
  · subst r
    simp [pairSum,block] at h0 ⊢
    omega
  have h1 := hp 1 (by omega)
  have h2 := hg 0 (by omega)
  have e0 : f 0%2=0 := by
    simp only [pairSum,Nat.zero_add,Nat.reduceAdd] at h0 h1 h2
    omega
  have hEven : ∀ i,i<r → f i%2=0 := by
    intro i
    induction i with
    | zero => exact fun _ => e0
    | succ i ih =>
      intro hi
      have he := ih (by omega)
      have hh := hp i (by omega)
      unfold pairSum at hh
      omega
  exact block_even_of_coefficients f 0 r (fun j _ hj => hEven j (by omega))

/-- Adjacent pairs form a parity-periodic sequence by the four-letter
window equations. The six-letter windows initialize both parities. -/
theorem order_two_pairs_even {r : ℕ} {f : ℕ → ℤ} (hr : 6≤r)
    (h4 : ∀ i,i+4≤r→(pairSum f i+pairSum f (i+2))%8=0)
    (h5 : ∀ i,i+5≤r→(pairSum f i+pairSum f (i+3))%8=0)
    (h6 : ∀ i,i+6≤r→(pairSum f i+pairSum f (i+4))%8=0) :
    ∀ i,i+2≤r→pairSum f i%2=0 := by
  have a := h4 0 (by omega)
  have b := h4 2 (by omega)
  have c := h6 0 (by omega)
  have d := h5 0 (by omega)
  have e := h4 1 (by omega)
  simp only [Nat.zero_add,Nat.reduceAdd] at a b c d e
  have e0 : pairSum f 0%2=0 := by omega
  have e1 : pairSum f 1%2=0 := by omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hi0 : i=0
    · simpa [hi0] using e0
    by_cases hi1 : i=1
    · simpa [hi1] using e1
    have hd : i-2+2=i := by omega
    have he := ih (i-2) (by omega) (by omega)
    have hh := h4 (i-2) (by omega)
    rw [hd] at hh
    omega

/-- The four spread occupied letters at positions 0,2,4,6 annihilate
the remaining common odd parity for arities at least seven. -/
theorem order_two_first_even {r : ℕ} {f : ℕ → ℤ} (hr : 7≤r)
    (h4 : ∀ i,i+4≤r→(pairSum f i+pairSum f (i+2))%8=0)
    (h5 : ∀ i,i+5≤r→(pairSum f i+pairSum f (i+3))%8=0)
    (hs : (f 0+f 2+f 4+f 6)%8=0) : f 0%2=0 := by
  have a0 := h4 0 (by omega)
  have a1 := h4 1 (by omega)
  have a2 := h4 2 (by omega)
  have b0 := h5 0 (by omega)
  have b2 := h5 2 (by omega)
  simp only [pairSum,Nat.zero_add,Nat.reduceAdd] at a0 a1 a2 b0 b2
  omega

theorem order_two_total_even {r : ℕ} {f : ℕ → ℤ} (hr : 6≤r)
    (h : ObservesAt 2 8 r f) : block f 0 r%2=0 := by
  obtain ⟨h4,h5,h6,h7⟩ := pair_observations2 h
  have ep := order_two_pairs_even hr h4 h5 h6
  by_cases hsix : r=6
  · subst r
    have e0 := ep 0 (by decide)
    have e2 := ep 2 (by decide)
    have e4 := ep 4 (by decide)
    simp [pairSum,block] at e0 e2 e4 ⊢
    omega
  have e0 := order_two_first_even (by omega : 7≤r) h4 h5 (h7 0 (by omega))
  have hEven : ∀ i,i<r→f i%2=0 := by
    intro i
    induction i with
    | zero => exact fun _ => e0
    | succ i ih =>
      intro hi
      have he := ih (by omega)
      have hp := ep i (by omega)
      unfold pairSum at hp
      omega
  exact block_even_of_coefficients f 0 r (fun j _ hj => hEven j (by omega))

/-- The full four-letter word already obstructs arity four. -/
theorem order_two_four_even {f : ℕ→ℤ} (h : ObservesAt 2 8 4 f) :
    block f 0 4%2=0 := by
  have hh := (pair_observations2 h).1 0 (by decide)
  simp [pairSum,block] at hh ⊢
  omega

end P113Ternary
