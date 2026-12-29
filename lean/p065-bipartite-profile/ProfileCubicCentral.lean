import ProfileCubicPair

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma low_two_row_extract {p c : ℝ} {m b : ℕ} (hm : 0<m) (hb : b<m)
    (hc : lowCandidate p 3 m (m+b) c) :
    ∃ x y : ℕ, 2*x≤m ∧ 2*y≤m ∧ x+y=b ∧ c=F m p x+F m p y := by
  have hr : (m+b)/m=1 := div_exact hm hb (by omega)
  rcases hc with ⟨h,_⟩|⟨x,y,e,h,hc⟩
  · omega
  unfold rowOK at h
  rw [hr] at h
  change 1<3 ∧ 2*x≤m ∧ 2*y≤m ∧ (e>0→2*(y+1)≤m) ∧
    (1=0→y=0∧e=0) ∧ (1>0→e<1) ∧ m+b=1*m+x+1*y+e ∧ x+1*y+e<m at h
  obtain ⟨_,hx,hy,_,_,he,hMass,_⟩ := h
  have he0 : e=0 := by have := he (by decide); omega
  refine ⟨x,y,hx,hy,by omega,?_⟩
  rw [hc]
  simp [rowCost,hr,he0]

lemma low_two_balanced_cube_candidate {m b : ℕ} (hm : 2≤m) (hb : 2*b≤m) :
    lowCandidate 3 3 m (m+b) (twoBalancedCube m b) := by
  let d := b/2
  let z := (b+1)/2
  have hsum : d+z=b := by dsimp [d,z]; omega
  have hr : (m+b)/m=1 := div_exact (by omega) (show b<m by omega) (by omega)
  right
  refine ⟨z,d,0,?_,?_⟩
  · unfold rowOK
    rw [hr]
    change 1<3 ∧ 2*z≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
      (1=0→d=0∧(0:ℕ)=0) ∧ (1>0→0<1) ∧ m+b=1*m+z+1*d+0 ∧ z+1*d+0<m
    exact ⟨by omega,by dsimp [z]; omega,by dsimp [d]; omega,by omega,by omega,by omega,by omega,by omega⟩
  · unfold twoBalancedCube
    simp [rowCost,hr,d,z] <;> ring

/-- Exact original minimum on the entire central smaller-shore interval.
    No assumed restriction to equal two quotas. -/
theorem cubic_central_exact {m b : ℕ} (hm : 2≤m) (hb : 2*b≤m) :
    minimumValue 3 3 m (m+b)=some (twoBalancedCube m b) := by
  have ha : m+b≤3*m := by omega
  have hmember : candidate 3 3 m (m+b) (twoBalancedCube m b) :=
    Or.inl (low_two_balanced_cube_candidate hm hb)
  have hall (c : ℝ) (hc : candidate 3 3 m (m+b) c) : twoBalancedCube m b≤c := by
    by_cases hb0 : b=0
    · obtain ⟨x,hx,hcx⟩ := candidate_realized (by norm_num : (1:ℝ)≤3) ha hc
      have h0 : 0≤c := by
        rw [←hcx]
        unfold cost
        exact Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
          (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _)
      simpa [twoBalancedCube,hb0,zero_cost (by norm_num : (1:ℝ)≤3)] using h0
    rcases hc with hc|hc
    · obtain ⟨x,y,hx,hy,hs,hc⟩ := low_two_row_extract (by omega : 0<m) (show b<m by omega) hc
      rw [hc]
      exact two_balanced_cube_lower (by omega) hb hs
    · have hmass : 3*m-(m+b)=m+(m-b) := by omega
      rw [hmass] at hc
      obtain ⟨x,y,hx,hy,hs,hc⟩ := low_two_row_extract (by omega : 0<m) (show m-b<m by omega) hc
      rw [hc]
      exact two_low_trim_lower (by omega) hb (by omega) hx hy
  simp only [minimumValue,if_pos ha]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmember,fun c hc=>hall c (values_iff.mp hc)⟩

lemma two_balanced_cube_monotone {m b b' : ℕ} (h : b≤b') (hb : 2*b'≤m) :
    twoBalancedCube m b≤twoBalancedCube m b' := by
  have hm (u v : ℕ) (huv : u≤v) (hv : 2*v≤m) : F m 3 u≤F m 3 v := by
    rcases eq_or_lt_of_le huv with rfl|huv
    · exact le_rfl
    · exact (low_strict (m:=(m:ℝ)) (x:=u) (y:=v) (by norm_num : (1:ℝ)≤3) (by positivity)
        (by exact_mod_cast huv) (by exact_mod_cast hv)).le
  unfold twoBalancedCube
  exact add_le_add (hm _ _ (by omega) (by omega)) (hm _ _ (by omega) (by omega))

lemma two_balanced_center_eq (m : ℕ) : twoBalancedCube m (m/2)=threeCenterCap 3 m := by
  unfold twoBalancedCube threeCenterCap
  rw [show m/2/2=m/4 by omega]

theorem cubic_center_exact {m : ℕ} (hm : 2≤m) :
    minimumValue 3 3 m (m+m/2)=some (threeCenterCap 3 m) := by
  rw [←two_balanced_center_eq]
  exact cubic_central_exact hm (by omega)

#print axioms cubic_central_exact
#print axioms cubic_center_exact
end
end SparsePartition.RealPower
