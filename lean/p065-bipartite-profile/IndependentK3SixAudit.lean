import ProfileK3AsymptoticSix

namespace SparsePartition.RealPower
noncomputable section

-- Direct controls from the new conditional theorem, not from native_decide.
-- The exact scalar values were frozen before qualification.
example : maximumValue 6 3 8 = some 6089617 := by
  have h := three_cross_exact (p:=6) (m:=8) (j:=5)
  norm_num [threeCrossMaximum,threeOuterScore,threeBalanced,threeCut,threeCenterCap,
    F,g,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast] at h
  exact h

example : maximumValue 6 3 16 = some 27680640625 := by
  have h := three_cross_exact (p:=6) (m:=16) (j:=10)
  norm_num [threeCrossMaximum,threeOuterScore,threeBalanced,threeCut,threeCenterCap,
    F,g,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast] at h
  exact h

-- Negative controls: the conditions cannot be silently ignored.
example : ¬threeCenterCap 6 24 ≤ threeCrossMaximum 6 24 16 := by
  norm_num [threeCenterCap,threeCrossMaximum,threeOuterScore,threeBalanced,threeCut,F,g,
    show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]

example : ¬F 5 6 (3*(5/4):ℕ)≤threeBalanced 6 5 (3*(5/4)) := by
  norm_num [threeBalanced,F,g,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]

-- The original central shore is exact when m is divisible by four.
-- This avoids a large finite reduction in the negative control.
theorem center_exact_six {p : ℝ} {d : ℕ} (hp : 6≤p) (hd : 0<d) :
    minimumValue p 3 (4*d) (6*d)=some (2*F (4*d:ℕ) p d) := by
  let m := 4*d
  let a := 6*d
  have hm : 0<m := by dsimp [m]; omega
  have ha : a≤3*m := by dsimp [a,m]; omega
  have hr : a/m=1 := div_exact hm (show 2*d<m by dsimp [m]; omega)
    (show a=1*m+2*d by dsimp [m,a]; omega)
  have hrow : rowOK 3 m a d d 0 := by
    unfold rowOK
    rw [hr]
    change 1<3 ∧ 2*d≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
      (1=0→d=0∧(0:ℕ)=0) ∧ (1>0→0<1) ∧ a=1*m+d+1*d+0 ∧ d+1*d+0<m
    dsimp [m,a]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hmember : candidate p 3 m a (2*F m p d) := by
    refine Or.inl (Or.inr ⟨d,d,0,hrow,?_⟩)
    simp [rowCost,hr] <;> ring
  have hlow (c : ℝ) (hc : lowCandidate p 3 m a c) : 2*F m p d≤c := by
    rcases hc with ⟨h,_⟩|⟨z,x,e,h,hc⟩
    · dsimp [a,m] at h; omega
    unfold rowOK at h
    rw [hr] at h
    change 1<3 ∧ 2*z≤m ∧ 2*x≤m ∧ (e>0→2*(x+1)≤m) ∧
      (1=0→x=0∧e=0) ∧ (1>0→e<1) ∧ a=1*m+z+1*x+e ∧ z+1*x+e<m at h
    obtain ⟨_,hz,hx,_,_,he,hM,_⟩ := h
    have he0 : e=0 := by have := he (by decide); omega
    have hsum : (z:ℝ)+(x:ℝ)=2*(d:ℝ) := by
      exact_mod_cast (show z+x=2*d by dsimp [a,m] at hM; omega)
    have hX := grid_tangent_six hp hm (show 4*d≤m from le_rfl) hx
    have hZ := grid_tangent_six hp hm (show 4*d≤m from le_rfl) hz
    let L := (m*m:ℝ)^p*D 1 p ((d:ℝ)/m)/m
    have hcancel := congrArg (fun v:ℝ=>v*L) hsum
    change F m p d+((x:ℝ)-d)*L≤F m p x at hX
    change F m p d+((z:ℝ)-d)*L≤F m p z at hZ
    rw [hc]
    simp [rowCost,hr,he0] <;> linarith only [hX,hZ,hcancel]
  have hall (c : ℝ) (hc : candidate p 3 m a c) : 2*F m p d≤c := by
    rcases hc with hc|hc
    · exact hlow c hc
    · have he : 3*m-a=a := by dsimp [m,a]; omega
      rw [he] at hc
      exact hlow c hc
  change minimumValue p 3 m a=some (2*F m p d)
  simp only [minimumValue,if_pos ha]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmember,fun c hc=>hall c (values_iff.mp hc)⟩

-- Genuine negative control in the original graph maximum, not just a
-- failed sufficient condition: d=6 gives the central shore a=36.
example : maximumValue 6 3 24 ≠ some 3057058104194 := by
  intro h
  have hcenter := center_exact_six (p:=6) (d:=6) (by norm_num) (by decide)
  have hmem : (2*F 24 6 6)∈maxValues 6 3 24 := by
    exact List.mem_filterMap.mpr ⟨36,List.mem_range.mpr (by decide),by simpa using hcenter⟩
  have hh := (List.max?_eq_some_iff.mp h).2 _ hmem
  norm_num [F,g,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast] at hh

#check tangent_support_six
#check secant_support_six
#check three_outer_exact
#check three_cross_exact
#check three_exact_if_outer_witness
#check sigmaSix_strict_gap
#check three_large_exact
#check three_large_normalized
#check three_high_power_asymptotic
#print axioms center_exact_six
#print axioms tangent_support_six
#print axioms secant_support_six
#print axioms three_outer_exact
#print axioms three_cross_exact
#print axioms three_exact_if_outer_witness
#print axioms sigmaSix_strict_gap
#print axioms three_large_exact
#print axioms three_large_normalized
#print axioms three_high_power_asymptotic
end
end SparsePartition.RealPower
