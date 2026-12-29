import ProfilePhaseGrid

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma phase_low_threeBalanced_candidate {p : ℝ} {m a : ℕ} (hm : 0<m)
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

lemma phase_low_threeBalanced_lower {p c v h : ℝ} {m a q : ℕ} (hp : 3≤p) (hm : 2≤m)
    (hq : 4*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (ha : a≤3*q) (hc : lowCandidate p 3 m a c) :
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
    have hh := phase_threeBalanced_lower hp hm hq hqv hv hvh hh ht hlarge ha (show z+d+d=a by omega) hz hd hd
    norm_num
    linarith only [hh]
  · rw [hE] at hmass ⊢
    have hh := phase_threeBalanced_lower hp hm hq hqv hv hvh hh ht hlarge ha (show z+d+(d+1)=a by omega) hz hd (hde (by omega))
    push_cast at hh
    norm_num
    linarith only [hh]

theorem phase_three_outer_exact {p v h : ℝ} {m a q : ℕ} (hp : 3≤p) (hm : 2≤m)
    (hq : 4*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (ha : a≤3*q) : minimumValue p 3 m a=some (threeOuterScore p m a) := by
  have ham : a<m := by omega
  have haa : a≤3*m := by omega
  have hB : candidate p 3 m a (threeBalanced p m a) :=
    Or.inl (phase_low_threeBalanced_candidate (by omega) (by omega))
  have hS := candidate_single (k:=3) (show 0<m by omega) (show 1≤p by linarith) haa
  rw [Nat.mod_eq_of_lt ham] at hS
  unfold threeOuterScore
  have hmem := min_candidate hB hS
  have hlow : ∀ d,candidate p 3 m a d→min (threeBalanced p m a) (F m p a)≤d := by
    intro c hc
    rcases hc with hc|hc
    · exact (min_le_left _ _).trans (phase_low_threeBalanced_lower hp hm hq hqv hv hvh hh ht hlarge ha hc)
    · by_cases ha0 : a=0
      · subst a
        have hc0 : 0≤c := by
          obtain ⟨x,hx,hh⟩ := low_candidate_realized (show 1≤p by linarith) hc
          rw [←hh]
          unfold cost
          exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg
            (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _)
        exact (min_le_right _ _).trans (by simpa [zero_cost (show 1≤p by linarith)] using hc0)
      · rw [complement_three_low (show 1≤p by linarith) (show 0<m by omega) (by omega) ham hc]
        exact min_le_right _ _
  simp only [minimumValue,if_pos haa]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmem,fun c hc=>hlow c (values_iff.mp hc)⟩

lemma phase_balanced_step {p : ℝ} {m a : ℕ} (hp : 1≤p)
    (ha : a<3*(m/4)) : threeBalanced p m a≤threeBalanced p m (a+1) := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hd : 2*(d+1)≤m := by dsimp [d] at *; omega
  have hF : F m p d≤F m p ((d:ℝ)+1) := (low_strict
    (show 1≤p by linarith) (by positivity : (0:ℝ)≤d)
    (by linarith : (d:ℝ)<(d:ℝ)+1) (by exact_mod_cast hd)).le
  have hcases : e=0 ∨ e=1 ∨ e=2 := by omega
  change ((3-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1) ≤
    ((3-(a+1)%3:ℕ):ℝ)*F m p ((a+1)/3:ℕ) + (((a+1)%3:ℕ):ℝ)*F m p ((((a+1)/3:ℕ):ℝ)+1)
  rcases hcases with h|h|h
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

lemma phase_balanced_monotone {p : ℝ} {m a b : ℕ} (hp : 1≤p)
    (hab : a≤b) (hb : b≤3*(m/4)) : threeBalanced p m a≤threeBalanced p m b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (phase_balanced_step hp (by omega))


-- Last crossing uses the actual low integer triple (floor(m/2),0,0),
-- including odd m, not a continuous half-vertex test.
lemma phase_cross_exists {p v h : ℝ} {m q : ℕ} (hp : 3≤p) (hm : 2≤m)
    (hq : 4*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (hmid : m/2≤3*q) :
    ∃ j, m/2≤j ∧ j≤3*q ∧ threeBalanced p m j≤F m p j ∧
      (j<3*q→F m p (j+1:ℕ)≤threeBalanced p m (j+1)) := by
  classical
  let S := (Finset.Icc (m/2) (3*q)).filter (fun j=>threeBalanced p m j≤F m p j)
  have hstart : threeBalanced p m (m/2)≤F m p (m/2:ℕ) := by
    have h := phase_threeBalanced_lower (x:=m/2) (y:=0) (z:=0) hp hm hq hqv hv hvh hh ht hlarge
      hmid (by omega) (by omega) (by omega) (by omega)
    simpa [zero_cost (show 1≤p by linarith)] using h
  have hm0 : m/2∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hmid⟩,hstart⟩
  let j := S.max' ⟨_,hm0⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem S ⟨_,hm0⟩)
  have hJ := Finset.mem_Icc.mp hj.1
  refine ⟨j,hJ.1,hJ.2,hj.2,?_⟩
  intro hlt
  by_contra! hbad
  have hn : j+1∈S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hbad.le⟩
  have h := Finset.le_max' S (j+1) hn
  change j+1≤j at h
  omega

def phaseCut (q j : ℕ) : ℕ := min (j+1) (3*q)
def phaseOuterMaximum (p : ℝ) (m q j : ℕ) : ℝ :=
  max (threeOuterScore p m j) (threeOuterScore p m (phaseCut q j))

lemma phase_cross_controls {p : ℝ} {m q j a : ℕ} (hp : 3≤p) (hq : 4*q≤m)
    (hj0 : m/2≤j) (hj : j≤3*q)
    (htrue : threeBalanced p m j≤F m p j)
    (hnext : j<3*q→F m p (j+1:ℕ)≤threeBalanced p m (j+1))
    (ha : a≤3*q) :
    threeOuterScore p m a≤phaseOuterMaximum p m q j := by
  unfold phaseOuterMaximum
  by_cases haj : a≤j
  · have hb := phase_balanced_monotone (show 1≤p by linarith) haj (show j≤3*(m/4) by omega)
    exact (min_le_left _ _).trans (hb.trans (by
      unfold threeOuterScore; rw [min_eq_left htrue]; exact le_max_left _ _))
  · have hj' : j<3*q := by omega
    have hcut : phaseCut q j=j+1 := by unfold phaseCut; omega
    have hb := single_high_anti (m:=m) (show 1≤p by linarith) (a:=j+1) (b:=a)
      (by omega) (by omega) (by omega)
    rw [hcut]
    exact (min_le_right _ _).trans (hb.trans (by
      unfold threeOuterScore; rw [min_eq_right (hnext hj')]; exact le_max_right _ _))

-- Original global graph profile, exact max of the actual center and two actual
-- adjacent scores. The center is no longer an assumed upper-only gate.
theorem phase_cross_exact {p v h : ℝ} {m q j : ℕ} (hp : 3≤p) (hm : 2≤m)
    (hq : 4*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (hj0 : m/2≤j) (hj : j≤3*q)
    (htrue : threeBalanced p m j≤F m p j)
    (hnext : j<3*q→F m p (j+1:ℕ)≤threeBalanced p m (j+1))
    (hend : F m p (3*q:ℕ)≤threeBalanced p m (3*q)) :
    maximumValue p 3 m=some (max (threeCenterCap p m) (phaseOuterMaximum p m q j)) := by
  let T:=3*q
  let O:=phaseOuterMaximum p m q j
  let H:=threeCenterCap p m
  have hcov (a : ℕ) (ha : a≤T) : threeOuterScore p m a≤O :=
    phase_cross_controls hp hq hj0 hj htrue hnext ha
  have hout (a : ℕ) (ha : a≤T) : (values p 3 m a).min?=some (threeOuterScore p m a) := by
    simpa [minimumValue,show a≤3*m by omega] using
      phase_three_outer_exact hp hm hq hqv hv hvh hh ht hlarge ha
  have hcenter : (values p 3 m (m+m/2)).min?=some H := by
    simpa [minimumValue,show m+m/2≤3*m by omega,H] using center_exact_three hp hm
  have hnorm (a : ℕ) (ha : a≤T) :
      candidate p 3 m a (threeOuterScore p m a) ∧
      ∀ c,candidate p 3 m a c→threeOuterScore p m a≤c :=
    ⟨values_iff.mp (List.min?_eq_some_iff.mp (hout a ha)).1,
      fun c hc=>(List.min?_eq_some_iff.mp (hout a ha)).2 c (values_iff.mpr hc)⟩
  have hflip (a : ℕ) (ha : a≤3*m) (c : ℝ) :
      candidate p 3 m (3*m-a) c↔candidate p 3 m a c := by
    unfold candidate
    rw [show 3*m-(3*m-a)=a by omega,or_comm]
  change maximumValue p 3 m=some (max H O)
  apply maxValue_of_bounds (by omega) (show 1≤p by linarith)
  · intro a ha
    let b:=min a (3*m-a)
    have hb : 2*b≤3*m := by dsimp [b]; omega
    have hb' : b≤3*m := by omega
    have htransfer : ∀ c,candidate p 3 m b c→candidate p 3 m a c := by
      intro c hc
      by_cases h : a≤3*m-a
      · have he : b=a := min_eq_left h
        rwa [he] at hc
      · have he : b=3*m-a := min_eq_right (by omega)
        rw [he] at hc
        exact (hflip a ha c).mp hc
    by_cases h1 : b≤T
    · exact ⟨_,htransfer _ (hnorm b h1).1,(hcov b h1).trans (le_max_right _ _)⟩
    · by_cases h2 : b<m
      · have hsingle := candidate_single (k:=3) (show 0<m by omega) (show 1≤p by linarith) hb'
        rw [Nat.mod_eq_of_lt h2] at hsingle
        have hanti := single_high_anti (show 1≤p by linarith) (a:=T) (b:=b)
          (by omega) (by omega) h2.le
        have hT : threeOuterScore p m T=F m p T := min_eq_right hend
        exact ⟨_,htransfer _ hsingle,(hanti.trans (hT ▸ hcov T le_rfl)).trans (le_max_right _ _)⟩
      · obtain ⟨c,hc,hbound⟩ := central_pair_candidate (show 1≤p by linarith) hm (by omega) hb
        exact ⟨c,htransfer c hc,hbound.trans (le_max_left _ _)⟩
  · rcases le_total O H with hc|hc
    · refine ⟨m+m/2,by omega,?_⟩
      rw [max_eq_left hc]
      intro c hmem
      exact (List.min?_eq_some_iff.mp hcenter).2 c (values_iff.mpr hmem)
    · rw [max_eq_right hc]
      have hcut : phaseCut q j≤T := min_le_right _ _
      have hj' : j≤3*m := by omega
      have hc' : phaseCut q j≤3*m := by omega
      rcases le_total (threeOuterScore p m j) (threeOuterScore p m (phaseCut q j)) with h|h
      · refine ⟨phaseCut q j,hc',?_⟩
        intro c hc
        change max (threeOuterScore p m j) (threeOuterScore p m (phaseCut q j))≤c
        rw [max_eq_right h]
        exact (hnorm _ hcut).2 c hc
      · refine ⟨j,hj',?_⟩
        intro c hc
        change max (threeOuterScore p m j) (threeOuterScore p m (phaseCut q j))≤c
        rw [max_eq_left h]
        exact (hnorm _ hj).2 c hc

#print axioms phase_three_outer_exact
#print axioms phase_cross_exists
#print axioms phase_cross_exact
end
end SparsePartition.RealPower
