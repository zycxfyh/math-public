import ProfileGeneralKTerminal

namespace SparsePartition.RealPower
noncomputable section

/-- The integer balanced score is strictly increasing until the
    low-coordinate cutoff. The existing exact increment lemma supplies
    hstep; this lemma records the strict upgrade without redoing its
    quotient/remainder proof. -/
lemma general_balanced_strict_of_step {p : ℝ} {k m q : ℕ}
    (hp : 3 ≤ p) (hk : 0 < k) (hq : 2*q ≤ m)
    (hstep : ∀ a < k*q,
      generalBalancedScore p m k (a+1) =
        generalBalancedScore p m k a + (F m p ((a/k+1:ℕ):ℝ) - F m p (a/k:ℕ))) :
    ∀ a b : ℕ, a < b → b ≤ k*q →
      generalBalancedScore p m k a < generalBalancedScore p m k b := by
  have hsucc (a : ℕ) (ha : a < k*q) :
      generalBalancedScore p m k a < generalBalancedScore p m k (a+1) := by
    have hd : a/k < q := (Nat.div_lt_iff_lt_mul hk).2 (by simpa [Nat.mul_comm] using ha)
    have hd2 : 2*(a/k+1) ≤ m := by omega
    have hlow := low_strict (m:=m) (show 1≤p by linarith)
      (show 0≤((a/k:ℕ):ℝ) by positivity)
      (show ((a/k:ℕ):ℝ)<((a/k+1:ℕ):ℝ) by exact_mod_cast (show a/k<a/k+1 by omega))
      (show (2:ℝ)*((a/k+1:ℕ):ℝ)≤m by exact_mod_cast hd2)
    rw [hstep a ha]
    linarith only [hlow]
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    have hb' : b < k*q := by omega
    by_cases he : a=b
    · subst a
      exact hsucc b hb'
    · exact (ih (by omega) (by omega)).trans (hsucc b hb')

/-- Strict exclusion at the genuine original profile. This only consumes
    the already proved low-row minimum, the exact crossing maximum,
    a strict form of the prior size gate, and strict monotonicity on
    the two relevant integer intervals. The caller discharges these
    explicit hypotheses using the existing general-k modules.
    No classification of arbitrary triangle-free graphs. -/
theorem general_argmax_of_strict_bounds
    {p : ℝ} {k m q j : ℕ} {C : ℝ}
    (hT : k*q < m) (hj0 : m/2 ≤ j) (hj : j ≤ k*q)
    (hB : generalBalancedScore p m k j ≤ F m p j)
    (hN : j < k*q →
      F m p (j+1:ℕ) ≤ generalBalancedScore p m k (j+1))
    (hEnd : F m p (k*q:ℕ) ≤ generalBalancedScore p m k (k*q))
    (hC : C = generalOuterMaximum p k m q j)
    (hLeft : ∀ a b : ℕ, a<b → b≤k*q →
      generalBalancedScore p m k a < generalBalancedScore p m k b)
    (hRight : ∀ a b : ℕ, j+1≤a → a<b → b<m →
      F m p b < F m p a)
    (hTail : ∀ a : ℕ, k*q<a → a<m → F m p a < F m p (k*q:ℕ))
    (hOuter : ∀ a ≤ k*q,
      minimumValue p k m a=some (generalOuterScore p k m a))
    (hTbound : generalOuterScore p k m (k*q) ≤ C)
    (hSingle : ∀ a, k*q<a → a<m → ∃ c,
      minimumValue p k m a=some c ∧ c≤F m p a)
    (hMiddle : ∀ a, m≤a → 2*a≤k*m → ∃ c,
      minimumValue p k m a=some c ∧ c<C) :
    ∀ a, 2*a≤k*m →
      (minimumValue p k m a=some C ↔
        (a=j ∨ a=generalCut k q j) ∧ generalOuterScore p k m a=C) := by
  have hjC : generalOuterScore p k m j ≤ C := by
    rw [hC]
    exact le_max_left _ _
  have hcutC : generalOuterScore p k m (generalCut k q j) ≤ C := by
    rw [hC]
    exact le_max_right _ _
  have hjScore : generalOuterScore p k m j=generalBalancedScore p m k j := by
    exact min_eq_left hB
  have hEndScore : generalOuterScore p k m (k*q)=F m p (k*q:ℕ) := by
    exact min_eq_right hEnd
  intro a ha
  constructor
  · intro hmax
    by_cases hmid : m≤a
    · obtain ⟨c,hc,hlt⟩ := hMiddle a hmid ha
      have he := Option.some.inj (hc.symm.trans hmax)
      exact False.elim (hlt.ne he)
    by_cases htail : k*q<a
    · obtain ⟨c,hc,hcF⟩ := hSingle a htail (by omega)
      have he := Option.some.inj (hc.symm.trans hmax)
      have hlt : c<C := hcF.trans_lt ((hTail a htail (by omega)).trans_le
        (by rw [←hEndScore]; exact hTbound))
      exact False.elim (hlt.ne he)
    have haT : a≤k*q := by omega
    have hscore : generalOuterScore p k m a=C := Option.some.inj ((hOuter a haT).symm.trans hmax)
    refine ⟨?_,hscore⟩
    by_contra hnot
    push_neg at hnot
    obtain ⟨haj,hac⟩ := hnot
    by_cases hsmall : a<j
    · have hlt : generalOuterScore p k m a<C :=
        (min_le_left _ _).trans_lt ((hLeft a j hsmall hj).trans_le
          (by rw [←hjScore]; exact hjC))
      exact hlt.ne hscore
    have hJ : j<k*q := by omega
    have hcut : generalCut k q j=j+1 := min_eq_left (by omega)
    have hlarge : j+1<a := by rw [hcut] at hac; omega
    have hcutScore : generalOuterScore p k m (generalCut k q j)=F m p (j+1:ℕ) := by
      rw [hcut]
      exact min_eq_right (hN hJ)
    have hlt : generalOuterScore p k m a<C :=
      (min_le_right _ _).trans_lt ((hRight (j+1) a le_rfl hlarge (by omega)).trans_le
        (by rw [←hcutScore]; exact hcutC))
    exact hlt.ne hscore
  · rintro ⟨ha|ha,hscore⟩
    · subst a
      simpa [hscore] using hOuter j hj
    · subst a
      simpa [hscore] using hOuter (generalCut k q j) (min_le_right _ _)

#print axioms general_balanced_strict_of_step
#print axioms general_argmax_of_strict_bounds
end
end SparsePartition.RealPower

namespace SparsePartition.RealPower
noncomputable section

/-- Exact location, assuming the genuine floor witness and maximal
    crossing. The real-power Jensen/crossing bridge supplies hJupper;
    the floor bounds are explicit to avoid a hidden rounding premise. -/
theorem general_argmax_location
    {p u : ℝ} {k m q j d : ℕ}
    (hk : 0<k) (hd : (d:ℝ)≤u*m) (hdnext : u*m<(d:ℝ)+1)
    (hd0 : m/2≤k*d) (hdT : k*d≤k*q)
    (hfloor : generalBalancedScore p m k (k*d)≤F m p (k*d:ℕ))
    (hlast : ∀ b, m/2≤b → b≤k*q →
      generalBalancedScore p m k b≤F m p b → b≤j)
    (hJupper : (j:ℝ)≤(k:ℝ)*u*m) :
    ∀ a, (a=j ∨ a=generalCut k q j) → k*d≤a ∧
      (k:ℝ)*u*m-k<(a:ℝ) ∧ (a:ℝ)≤(k:ℝ)*u*m+1 := by
  have hdj := hlast (k*d) hd0 hdT hfloor
  have hcutL : k*d≤generalCut k q j := le_min (by omega) hdT
  have hcutU : generalCut k q j≤j+1 := min_le_left _ _
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  intro a ha
  have hLa : k*d≤a := by
    rcases ha with rfl | rfl
    · exact hdj
    · exact hcutL
  have hUa : a≤j+1 := by
    rcases ha with rfl | rfl
    · omega
    · exact hcutU
  have hL : (k:ℝ)*(d:ℝ)≤(a:ℝ) := by exact_mod_cast hLa
  have hU : (a:ℝ)≤(j:ℝ)+1 := by exact_mod_cast hUa
  have hL' := mul_lt_mul_of_pos_left hdnext hkR
  exact ⟨hLa, by nlinarith only [hL,hL'], by linarith only [hU,hJupper]⟩

#print axioms general_argmax_location
end
end SparsePartition.RealPower
