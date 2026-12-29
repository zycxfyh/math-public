import ProfileCubicTaylor

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

def cubicOuterScore (m a : ℕ) : ℝ := min (threeBalanced 3 m a) (F m 3 a)

-- Pure shape realization for the rounded-three upper bound; no convexity or
-- assertion of optimality is used. m>=2 and a<m force all quotas low.
lemma cubic_rounded_candidate {m a : ℕ} (hm : 2≤m) (ha : a<m) :
    candidate 3 3 m a (threeBalanced 3 m a) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hmass : a=3*d+e := by dsimp [d,e]; omega
  have hr : a/m=0 := Nat.div_eq_of_lt ha
  have hd : 2*(d+1)≤m := by omega
  have hcost : threeBalanced 3 m a=((3-e:ℕ):ℝ)*F m 3 d+(e:ℝ)*F m 3 ((d:ℝ)+1) := rfl
  have he' : e=0∨e=1∨e=2 := by omega
  left; right
  rcases he' with h|h|h
  · refine ⟨d,d,0,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*d≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
        (2=0→d=0∧(0:ℕ)=0) ∧ (2>0→0<2) ∧ a=0*m+d+2*d+0 ∧ d+2*d+0<m
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr] <;> ring
  · refine ⟨d+1,d,0,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*(d+1)≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
        (2=0→d=0∧(0:ℕ)=0) ∧ (2>0→0<2) ∧ a=0*m+(d+1)+2*d+0 ∧ (d+1)+2*d+0<m
      exact ⟨by omega,hd,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add] <;> ring
  · refine ⟨d+1,d,1,?_,?_⟩
    · unfold rowOK; rw [hr]
      change 0<3 ∧ 2*(d+1)≤m ∧ 2*d≤m ∧ (1>0→2*(d+1)≤m) ∧
        (2=0→d=0∧1=0) ∧ (2>0→1<2) ∧ a=0*m+(d+1)+2*d+1 ∧ (d+1)+2*d+1<m
      exact ⟨by omega,hd,by omega,fun _=>hd,by omega,by omega,by omega,by omega⟩
    · rw [hcost,h]
      simp [rowCost,hr,Nat.cast_add] <;> ring

lemma cubic_outer_candidate {m a : ℕ} (hm : 2≤m) (ha : a<m) :
    candidate 3 3 m a (cubicOuterScore m a) := by
  have hS := candidate_single (k:=3) (by omega : 0<m) (by norm_num : (1:ℝ)≤3) (show a≤3*m by omega)
  rw [Nat.mod_eq_of_lt ha] at hS
  exact min_candidate (cubic_rounded_candidate hm ha) hS

lemma cubic_balanced_step {m a : ℕ} (hm : 2≤m) (ha : a<m) :
    threeBalanced 3 m a≤threeBalanced 3 m (a+1) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hd : 2*(d+1)≤m := by dsimp [d]; omega
  have hF := (low_strict (m:=(m:ℝ)) (by norm_num : (1:ℝ)≤3)
    (by positivity : (0:ℝ)≤d) (by linarith : (d:ℝ)<(d:ℝ)+1) (by exact_mod_cast hd)).le
  have hc : e=0∨e=1∨e=2 := by omega
  change ((3-e:ℕ):ℝ)*F m 3 d+(e:ℝ)*F m 3 ((d:ℝ)+1)≤
    ((3-(a+1)%3:ℕ):ℝ)*F m 3 ((a+1)/3:ℕ)+(((a+1)%3:ℕ):ℝ)*F m 3 ((((a+1)/3:ℕ):ℝ)+1)
  rcases hc with h|h|h
  · have hD : (a+1)/3=d := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=1 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    norm_num <;> linarith
  · have hD : (a+1)/3=d := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=2 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    norm_num <;> linarith
  · have hD : (a+1)/3=d+1 := by dsimp [d,e] at *; omega
    have hE : (a+1)%3=0 := by dsimp [e] at *; omega
    rw [h,hD,hE]
    push_cast
    norm_num <;> linarith

lemma cubic_balanced_mono {m a b : ℕ} (hm : 2≤m) (hab : a≤b) (hb : b≤m) :
    threeBalanced 3 m a≤threeBalanced 3 m b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (cubic_balanced_step hm (by omega))

-- This bounds the outer scores; unlike high-p exact profile, it makes
-- no assertion that a rounded-three outer score is the actual minimum.
lemma cubic_outer_cross_bound {m j : ℕ} (hm : 2≤m) (hj0 : m/2≤j) (hj : j<m)
    (htrue : threeBalanced 3 m j≤F m 3 j)
    (hnext : F m 3 (j+1:ℕ)≤threeBalanced 3 m (j+1))
    (h0 : cubicOuterScore m j≤threeCenterCap 3 m)
    (h1 : cubicOuterScore m (j+1)≤threeCenterCap 3 m) :
    ∀ a≤m,cubicOuterScore m a≤threeCenterCap 3 m := by
  intro a ha
  unfold cubicOuterScore at h0 h1 ⊢
  rw [min_eq_left htrue] at h0
  rw [min_eq_right hnext] at h1
  by_cases h : a≤j
  · exact (min_le_left _ _).trans ((cubic_balanced_mono hm h hj.le).trans h0)
  · exact (min_le_right _ _).trans ((single_high_anti (m:=m) (p:=3) (by norm_num)
      (a:=j+1) (b:=a) (by omega) (by omega) ha).trans h1)

/-- Transfer any proved scalar outer bound to the original graph maximum;
    exact central witness and complement are already kernel qualified. -/
theorem cubic_global_from_outer {m : ℕ} (hm : 2≤m)
    (hu : ∀ a<m,cubicOuterScore m a≤threeCenterCap 3 m) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  have hcenter := cubic_center_exact hm
  have hca : m+m/2≤3*m := by omega
  have hCm : (values 3 3 m (m+m/2)).min?=some (threeCenterCap 3 m) := by
    simpa [minimumValue,hca] using hcenter
  apply maxValue_of_bounds (by omega) (by norm_num : (1:ℝ)≤3)
  · intro a ha
    let b := min a (3*m-a)
    have hb : 2*b≤3*m := by dsimp [b]; omega
    have htransfer (c : ℝ) (hc : candidate 3 3 m b c) : candidate 3 3 m a c := by
      by_cases h : a≤3*m-a
      · have he : b=a := min_eq_left h
        simpa [he] using hc
      · have he : b=3*m-a := min_eq_right (by omega)
        rw [he] at hc
        unfold candidate at hc ⊢
        rw [show 3*m-(3*m-a)=a by omega,or_comm] at hc
        exact hc
    by_cases h : b<m
    · exact ⟨_,htransfer _ (cubic_outer_candidate hm h),hu b h⟩
    · let r:=b-m
      have hr : 2*r≤m := by dsimp [r]; omega
      have he : b=m+r := by dsimp [r]; omega
      have hc := cubic_central_exact hm hr
      have hmin : (values 3 3 m b).min?=some (twoBalancedCube m r) := by
        rw [he]
        simpa [minimumValue,show m+r≤3*m by omega] using hc
      refine ⟨_,htransfer _ (values_iff.mp (List.min?_eq_some_iff.mp hmin).1),?_⟩
      rw [←two_balanced_center_eq]
      exact two_balanced_cube_monotone (by omega) (by omega)
  · exact ⟨_,hca,fun c hc=>(List.min?_eq_some_iff.mp hCm).2 c (values_iff.mpr hc)⟩

#print axioms cubic_outer_cross_bound
#print axioms cubic_global_from_outer
end
end SparsePartition.RealPower
