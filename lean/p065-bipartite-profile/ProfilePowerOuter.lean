import ProfilePowerTriple

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

-- The rounded quotas are all low when m ≥ 2 and a < m.
lemma power_rounded_candidate {p : ℝ} {m a : ℕ} (hm : 2≤m) (ha : a<m) :
    candidate p 3 m a (threeBalanced p m a) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hmass : a=3*d+e := by dsimp [d,e]; omega
  have hr : a/m=0 := Nat.div_eq_of_lt ha
  have hd : 2*(d+1)≤m := by omega
  have hcost : threeBalanced p m a=((3-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1) := rfl
  have he' : e=0∨e=1∨e=2 := by omega
  left; right
  rcases he' with h|h|h
  · refine ⟨d,d,0,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*d≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
        (2=0→d=0∧(0:ℕ)=0) ∧ (2>0→0<2) ∧ a=0*m+d+2*d+0 ∧ d+2*d+0<m
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr]
      ring
  · refine ⟨d+1,d,0,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*(d+1)≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
        (2=0→d=0∧(0:ℕ)=0) ∧ (2>0→0<2) ∧ a=0*m+(d+1)+2*d+0 ∧ (d+1)+2*d+0<m
      exact ⟨by omega,hd,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add]
      ring
  · refine ⟨d+1,d,1,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*(d+1)≤m ∧ 2*d≤m ∧ (1>0→2*(d+1)≤m) ∧
        (2=0→d=0∧1=0) ∧ (2>0→1<2) ∧ a=0*m+(d+1)+2*d+1 ∧ (d+1)+2*d+1<m
      exact ⟨by omega,hd,by omega,fun _=>hd,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add]
      ring

lemma power_low_outer_lower {p c : ℝ} {m a : ℕ} (hp : 3≤p) (hm : 0<m)
    (ha : a<m) (hc : lowCandidate p 3 m a c) :
    threeOuterScore p m a≤c := by
  have hr : a/m=0 := Nat.div_eq_of_lt ha
  rcases hc with ⟨h,_⟩|⟨z,d,e,h,hc⟩
  · omega
  unfold rowOK at h
  rw [hr] at h
  change 0<3 ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (2=0→d=0∧e=0) ∧ (2>0→e<2) ∧ a=0*m+z+2*d+e ∧ z+2*d+e<m at h
  obtain ⟨_,hz,hd,hde,_,he,hmass,_⟩ := h
  have he' : e=0 ∨ e=1 := by have := he (by decide); omega
  rw [hc]
  unfold rowCost
  rw [hr]
  rcases he' with hE|hE
  · rw [hE] at hmass ⊢
    have hh := power_triple_lower hp hm ha.le (show z+d+d=a by omega)
    norm_num
    linarith only [hh]
  · rw [hE] at hmass ⊢
    have hh := power_triple_lower hp hm ha.le (show z+d+(d+1)=a by omega)
    push_cast at hh
    norm_num
    linarith only [hh]

-- The two feasible profiles supply matching upper bounds.
theorem power_outer_exact {p : ℝ} {m a : ℕ} (hp : 3≤p) (hm : 2≤m)
    (ha : a<m) : minimumValue p 3 m a=some (threeOuterScore p m a) := by
  have hm0 : 0<m := by omega
  have haa : a≤3*m := by omega
  have hB : candidate p 3 m a (threeBalanced p m a) :=
    power_rounded_candidate hm ha
  have hS := candidate_single (k:=3) hm0 (show 1≤p by linarith) haa
  rw [Nat.mod_eq_of_lt ha] at hS
  unfold threeOuterScore
  have hmem := min_candidate hB hS
  have hlow : ∀ d,candidate p 3 m a d→min (threeBalanced p m a) (F m p a)≤d := by
    intro c hc
    rcases hc with hc|hc
    · exact power_low_outer_lower hp hm0 ha hc
    · by_cases ha0 : a=0
      · subst a
        have hc0 : 0≤c := by
          obtain ⟨x,hx,hh⟩ := low_candidate_realized (show 1≤p by linarith) hc
          rw [←hh]
          unfold cost
          exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg
            (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _)
        exact (min_le_right _ _).trans (by simpa [zero_cost (show 1≤p by linarith)] using hc0)
      · rw [complement_three_low (show 1≤p by linarith) hm0 (by omega) ha hc]
        exact min_le_right _ _
  simp only [minimumValue,ite_eq_left haa]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmem,fun c hc=>hlow c (values_iff.mp hc)⟩

lemma power_balanced_step {p : ℝ} {m a : ℕ} (hp : 1≤p) (hm : 2≤m) (ha : a<m) :
    threeBalanced p m a≤threeBalanced p m (a+1) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hd : 2*(d+1)≤m := by dsimp [d]; omega
  have hF := (low_strict (m:=(m:ℝ)) hp
    (by positivity : (0:ℝ)≤d) (by linarith : (d:ℝ)<(d:ℝ)+1) (by exact_mod_cast hd)).le
  have hc : e=0∨e=1∨e=2 := by omega
  change ((3-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1)≤
    ((3-(a+1)%3:ℕ):ℝ)*F m p ((a+1)/3:ℕ)+(((a+1)%3:ℕ):ℝ)*F m p ((((a+1)/3:ℕ):ℝ)+1)
  rcases hc with h|h|h
  · have hD : (a+1)/3=d := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=1 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    norm_num
    linarith
  · have hD : (a+1)/3=d := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=2 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    norm_num
    linarith
  · have hD : (a+1)/3=d+1 := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=0 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    push_cast
    norm_num
    linarith

lemma power_balanced_mono {p : ℝ} {m a b : ℕ} (hp : 1≤p) (hm : 2≤m) (hab : a≤b) (hb : b≤m) :
    threeBalanced p m a≤threeBalanced p m b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (power_balanced_step hp hm (by omega))

#print axioms power_outer_exact
#print axioms power_balanced_mono
end
end SparsePartition.RealPower
