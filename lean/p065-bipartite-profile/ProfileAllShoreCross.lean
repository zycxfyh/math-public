import ProfileAllShoreProfiles
import ProfileSaturationBinary
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

lemma allShore_balanced_step_small {m s b : ℕ} {p : ℝ}
    (hp : 1≤p) (hs : 0<s) (hd : b/s<m/2) :
    generalBalancedScore p m s b < generalBalancedScore p m s (b+1) := by
  have he := low_strict (m:=m) hp
    (show 0≤((b/s:ℕ):ℝ) by positivity)
    (show ((b/s:ℕ):ℝ)<((b/s+1:ℕ):ℝ) by exact_mod_cast (show b/s<b/s+1 by omega))
    (show (2:ℝ)*((b/s+1:ℕ):ℝ)≤m by exact_mod_cast (show 2*(b/s+1)≤m by omega))
  rw [general_argmax_increment hs]
  linarith

lemma allShore_balanced_step_strict {m s b : ℕ} {p : ℝ}
    (hp : 1≤p) (hs : 2≤s) (hb : b<m-1) :
    generalBalancedScore p m s b < generalBalancedScore p m s (b+1) := by
  have h := Nat.mul_le_mul_right (m/2) hs
  apply allShore_balanced_step_small hp (by omega : 0<s)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<s)).2
  rw [Nat.mul_comm]
  omega

lemma allShore_outer_step_strict {m s b : ℕ} {p : ℝ}
    (hm : 2≤m) (hp : 1≤p) (hs : 3≤s) (hb : b<m) :
    generalBalancedScore p m s b < generalBalancedScore p m s (b+1) := by
  have h := Nat.mul_le_mul_right (m/2) hs
  apply allShore_balanced_step_small hp (by omega : 0<s)
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<s)).2
  rw [Nat.mul_comm]
  omega

/-- The only non-strict last-step exception is odd m and s=2.
On the entire interior domain the balanced score is nondecreasing. -/
lemma allShore_balanced_step_weak {m s b : ℕ} {p : ℝ}
    (hm : 2≤m) (hp : 1≤p) (hs : 2≤s) (hb : b<m) :
    generalBalancedScore p m s b ≤ generalBalancedScore p m s (b+1) := by
  by_cases hd : b/s<m/2
  · exact (allShore_balanced_step_small hp (by omega : 0<s) hd).le
  · have h := Nat.mul_le_mul_right (m/2+1) hs
    have hU : b/s<m/2+1 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<s)).2
      rw [Nat.mul_comm]
      omega
    have hEq : b/s=m/2 := by omega
    have hL := Nat.div_mul_le_self b s
    rw [hEq,Nat.mul_comm] at hL
    have h2 := Nat.mul_le_mul_right (m/2) hs
    have hmOdd : m=2*(m/2)+1 := by omega
    have hsym : F m p (m/2+1:ℕ)=F m p (m/2:ℕ) := by
      have H := symmetry (m:ℝ) p ((m/2:ℕ):ℝ)
      have hcast : (m:ℝ)-((m/2:ℕ):ℝ)=((m/2+1:ℕ):ℝ) := by
        have HC := congrArg (fun n : ℕ => (n:ℝ)) (show m-m/2=m/2+1 by omega)
        simpa only [Nat.cast_sub (Nat.div_le_self m 2)] using HC
      rw [hcast] at H
      exact H
    rw [general_argmax_increment (by omega : 0<s),hEq,hsym]
    linarith

private lemma strict_from_step {f : ℕ→ℝ} {N : ℕ}
    (h : ∀ a<N,f a<f (a+1)) :
    ∀ a b, a<b → b≤N → f a<f b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a=b
    · subst a; exact h b (by omega)
    · exact (ih (by omega) (by omega)).trans (h b (by omega))

private lemma weak_from_step {f : ℕ→ℝ} {N : ℕ}
    (h : ∀ a<N,f a≤f (a+1)) :
    ∀ a b, a≤b → b≤N → f a≤f b := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (h b (by omega))

theorem allShore_balanced_strict {m s : ℕ} {p : ℝ}
    (hp : 1≤p) (hs : 2≤s) :
    ∀ a b, a<b → b≤m-1 →
      generalBalancedScore p m s a<generalBalancedScore p m s b :=
  strict_from_step (fun _ h=>allShore_balanced_step_strict hp hs h)

theorem allShore_outer_strict {m s : ℕ} {p : ℝ}
    (hm : 2≤m) (hp : 1≤p) (hs : 3≤s) :
    ∀ a b, a<b → b≤m →
      generalBalancedScore p m s a<generalBalancedScore p m s b :=
  strict_from_step (fun _ h=>allShore_outer_step_strict hm hp hs h)

theorem allShore_balanced_weak {m s : ℕ} {p : ℝ}
    (hm : 2≤m) (hp : 1≤p) (hs : 2≤s) :
    ∀ a b, a≤b → b≤m →
      generalBalancedScore p m s a≤generalBalancedScore p m s b :=
  weak_from_step (fun _ h=>allShore_balanced_step_weak hm hp hs h)

lemma allShore_B_zero (p : ℝ) (m s : ℕ) (hp : 1≤p) :
    generalBalancedScore p m s 0=0 := by
  simp [generalBalancedScore,zero_cost hp]

lemma allShore_B_one {m s : ℕ} {p : ℝ} (hp : 1≤p) (hs : 2≤s) :
    generalBalancedScore p m s 1=F m p 1 := by
  unfold generalBalancedScore
  rw [Nat.div_eq_of_lt (by omega : 1<s),Nat.mod_eq_of_lt (by omega : 1<s)]
  norm_num [zero_cost hp]

lemma allShore_B_end_pos {m s : ℕ} {p : ℝ}
    (hm : 2≤m) (hp : 1≤p) (hs : 2≤s) :
    0<generalBalancedScore p m s m := by
  have hF : 0<F m p 1 := by
    unfold F g
    have H : (2:ℝ)≤m := by exact_mod_cast hm
    exact Real.rpow_pos_of_pos (by nlinarith) _
  rw [←allShore_B_one (m:=m) hp hs] at hF
  exact hF.trans_le (allShore_balanced_weak hm hp hs 1 m (by omega) le_rfl)

/-- Exact lower bracketing at the integer halfway point, including odd m. -/
theorem allShore_outer_half {m k : ℕ} {p : ℝ} (hm : 2≤m)
    (hk : 3≤k) (hp : (5:ℝ)/2≤p) :
    generalBalancedScore p m k (m/2)≤F m p (m/2:ℕ) := by
  classical
  have hp1 : 1≤p := by linarith
  by_cases hh : m/2=1
  · rw [hh,allShore_B_one hp1 (by omega : 2≤k)]
    norm_num
  have hh2 : 2≤m/2 := by omega
  by_contra! H
  obtain ⟨x,hx,hsingle⟩ := outer_singleton_realized (k:=k) (m:=m) (a:=m/2) (by omega) (by omega)
  have hopt := (outer_quota_no_cutoff hp hk (by omega : 0<m) (by omega : m/2≤m)).2 x hx
    |>.mpr (Or.inr ⟨hsingle,H.le⟩)
  obtain ⟨j,hj,hzero⟩ := hsingle
  obtain ⟨i,hi⟩ : ∃ i : Fin k,i≠j := by
    by_contra! h
    have he0 := h ⟨0,by omega⟩
    have he1 := h ⟨1,by omega⟩
    have he : (⟨0,by omega⟩ : Fin k)=⟨1,by omega⟩ := he0.trans he1.symm
    exact (by omega : 0≠1) (congrArg Fin.val he)
  have hstep := small_pair_step_five_halves (m:=m) (x:=0) (y:=m/2) hp
    (by omega) (by omega)
  have H' := costOnly_pair hopt hi (u:=1) (v:=m/2-1) (by omega) (by omega)
    (by rw [hzero i hi,hj]; omega)
  rw [hzero i hi,hj] at H'
  exact (not_lt_of_ge H') (by simpa using hstep)

/-- Scalar and strict exclusion certificate valid in any block once the
actual two-score profile and strict away-from-crossing facts are known. -/
theorem allShore_cross_local {A D : ℕ→ℝ} {j b : ℕ}
    (hA : A j≤D j) (hD : D (j+1)≤A (j+1))
    (hleft : b<j → A b<A j)
    (hright : j+1<b → D b<D (j+1)) :
    min (A b) (D b)≤max (A j) (D (j+1)) ∧
      (min (A b) (D b)=max (A j) (D (j+1)) →
       b=j ∨ b=j+1) := by
  by_cases hl : b<j
  · have h := (min_le_left (A b) (D b)).trans_lt ((hleft hl).trans_le (le_max_left (A j) (D (j+1))))
    exact ⟨h.le,fun he=>False.elim (h.ne he)⟩
  by_cases hr : j+1<b
  · have h := (min_le_right (A b) (D b)).trans_lt ((hright hr).trans_le (le_max_right (A j) (D (j+1))))
    exact ⟨h.le,fun he=>False.elim (h.ne he)⟩
  have hb : b=j ∨ b=j+1 := by omega
  rcases hb with rfl|rfl
  · rw [min_eq_left hA]
    exact ⟨le_max_left _ _,fun _=>Or.inl rfl⟩
  · rw [min_eq_right hD]
    exact ⟨le_max_right _ _,fun _=>Or.inr rfl⟩

#print axioms allShore_balanced_strict
#print axioms allShore_outer_strict
#print axioms allShore_balanced_weak
#print axioms allShore_B_end_pos
#print axioms allShore_outer_half
#print axioms allShore_cross_local
end
end SparsePartition.RealPower
