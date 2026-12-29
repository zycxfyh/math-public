import ProfileK3GridSix

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma low_threeBalanced_candidate {p : ℝ} {m a : ℕ} (hp : 6≤p) (hm : 0<m)
    (ha : a≤3*(m/4)) : lowCandidate p 3 m a (threeBalanced p m a) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hmass : a=3*d+e := by
    have h := Nat.mod_add_div a 3
    dsimp [d,e]; omega
  have ham : a<m := by omega
  have hr : a/m=0 := Nat.div_eq_of_lt ham
  have hd : 2*d≤m := by omega
  have hd' : e>0→2*(d+1)≤m := by omega
  have hcost : threeBalanced p m a =
      ((3-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p ((d:ℝ)+1) := rfl
  have hcases : e=0 ∨ e=1 ∨ e=2 := by omega
  right
  rcases hcases with h|h|h
  · refine ⟨d,d,0,?_,?_⟩
    · unfold rowOK
      rw [hr]
      simp only [Nat.zero_mul,zero_add,Nat.reduceSub,Nat.mul_zero,add_zero]
      exact ⟨by omega,hd,hd,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr] <;> ring
  · refine ⟨d+1,d,0,?_,?_⟩
    · unfold rowOK
      rw [hr]
      simp only [Nat.zero_mul,zero_add,Nat.reduceSub,Nat.mul_zero,add_zero]
      exact ⟨by omega,hd' (by omega),hd,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add] <;> ring
  · refine ⟨d+1,d,1,?_,?_⟩
    · unfold rowOK
      rw [hr]
      simp only [Nat.zero_mul,zero_add,Nat.reduceSub]
      exact ⟨by omega,hd' (by omega),hd,fun _=>hd' (by omega),by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add] <;> ring

lemma low_threeBalanced_lower {p c : ℝ} {m a : ℕ} (hp : 6≤p) (hm : 0<m)
    (ha : a≤3*(m/4)) (hc : lowCandidate p 3 m a c) :
    threeBalanced p m a≤c := by
  have ham : a<m := by omega
  have hr : a/m=0 := Nat.div_eq_of_lt ham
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
    have hh := threeBalanced_lower hp hm ha (show z+d+d=a by omega) hz hd hd
    norm_num
    linarith only [hh]
  · rw [hE] at hmass ⊢
    have hh := threeBalanced_lower hp hm ha (show z+d+(d+1)=a by omega) hz hd (hde (by omega))
    push_cast at hh
    norm_num
    linarith only [hh]

lemma complement_three_low {p c : ℝ} {m a : ℕ} (hp : 1≤p) (hm : 0<m)
    (ha0 : 0<a) (ha : a<m) (hc : lowCandidate p 3 m (3*m-a) c) : c=F m p a := by
  obtain ⟨h,_⟩|⟨z,d,e,h,hc⟩ := hc
  · omega
  have hr : (3*m-a)/m=2 := by
    exact div_exact hm (show m-a<m by omega) (show 3*m-a=2*m+(m-a) by omega)
  unfold rowOK at h
  rw [hr] at h
  change 2<3 ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (0=0→d=0∧e=0) ∧ (0>0→e<0) ∧ 3*m-a=2*m+z+0*d+e ∧ z+0*d+e<m at h
  obtain ⟨_,_,_,_,hzero,_,hmass,_⟩ := h
  have hde := hzero rfl
  have hz : z=m-a := by omega
  rw [hc]
  simp [rowCost,hr,hde.1,hde.2,hz,Nat.cast_sub ha.le,symmetry]

def threeOuterScore (p : ℝ) (m a : ℕ) : ℝ := min (threeBalanced p m a) (F m p a)

-- This is a statement about the verified original complete-bipartite
-- minimum and its exact one-exception profile, not an isolated scalar fit.
theorem three_outer_exact {p : ℝ} {m a : ℕ} (hp : 6≤p) (hm : 0<m)
    (ha : a≤3*(m/4)) : minimumValue p 3 m a=some (threeOuterScore p m a) := by
  have ham : a<m := by omega
  have haa : a≤3*m := by omega
  have hB : candidate p 3 m a (threeBalanced p m a) :=
    Or.inl (low_threeBalanced_candidate hp hm ha)
  have hS := candidate_single (k:=3) hm (show 1≤p by linarith) haa
  rw [Nat.mod_eq_of_lt ham] at hS
  unfold threeOuterScore
  have hmem := min_candidate hB hS
  have hlow : ∀ d,candidate p 3 m a d→min (threeBalanced p m a) (F m p a)≤d := by
    intro c hc
    rcases hc with hc|hc
    · exact (min_le_left _ _).trans (low_threeBalanced_lower hp hm ha hc)
    · by_cases ha0 : a=0
      · subst a
        have hc0 : 0≤c := by
          obtain ⟨x,hx,hh⟩ := low_candidate_realized (show 1≤p by linarith) hc
          rw [←hh]
          unfold cost
          exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg
            (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _)
        exact (min_le_right _ _).trans (by simpa [zero_cost (show 1≤p by linarith)] using hc0)
      · rw [complement_three_low (show 1≤p by linarith) hm (by omega) ham hc]
        exact min_le_right _ _
  simp only [minimumValue,if_pos haa]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmem,fun c hc=>hlow c (values_iff.mp hc)⟩

lemma three_outer_low_half {p : ℝ} {m a : ℕ} (hp : 6≤p) (hm : 0<m)
    (ha : a≤3*(m/4)) (hlo : 2*a≤m) :
    threeOuterScore p m a = threeBalanced p m a := by
  have h := threeBalanced_lower (x:=a) (y:=0) (z:=0) hp hm ha (by omega) hlo (by omega) (by omega)
  unfold threeOuterScore
  exact min_eq_left (by simpa [zero_cost (show 1≤p by linarith)] using h) 

#print axioms three_outer_exact
#print axioms three_outer_low_half
end
end SparsePartition.RealPower
