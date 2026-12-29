import ProfileK3OuterSix

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma balanced_step {p : ℝ} {m a : ℕ} (hp : 6≤p)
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

lemma balanced_monotone {p : ℝ} {m a b : ℕ} (hp : 6≤p)
    (hab : a≤b) (hb : b≤3*(m/4)) : threeBalanced p m a≤threeBalanced p m b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (balanced_step hp (by omega))

lemma single_high_anti {p : ℝ} {m a b : ℕ} (hp : 1≤p)
    (ha : m/2≤a) (hab : a≤b) (hb : b≤m) : F m p b≤F m p a := by
  rcases eq_or_lt_of_le hab with rfl|hab
  · exact le_rfl
  have h1 : (a:ℝ)<b := by exact_mod_cast hab
  have h2 : (m:ℝ)≤(a:ℝ)+b := by exact_mod_cast (show m≤a+b by omega)
  have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0≤(b:ℝ)-a by linarith)
    (show (m:ℝ)-a-b≤0 by linarith)
  have hbase : g m b≤g m a := by unfold g; nlinarith only [hprod]
  have hnonneg : 0≤g m b := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hb))
  exact Real.rpow_le_rpow hnonneg hbase (by linarith)

def threeCut (m j : ℕ) : ℕ := min (j+1) (3*(m/4))
def threeCrossMaximum (p : ℝ) (m j : ℕ) : ℝ :=
  max (threeOuterScore p m j) (threeOuterScore p m (threeCut m j))

lemma crossing_controls_every_outer {p : ℝ} {m j a : ℕ}
    (hp : 6≤p) (hm : 0<m) (hj0 : m/2≤j) (hj : j≤3*(m/4))
    (htrue : threeBalanced p m j≤F m p j)
    (hnext : j<3*(m/4)→F m p (j+1:ℕ)≤threeBalanced p m (j+1))
    (ha : a≤3*(m/4)) :
    threeOuterScore p m a≤threeCrossMaximum p m j := by
  unfold threeCrossMaximum
  by_cases haj : a≤j
  · have hb := balanced_monotone hp haj hj
    exact (min_le_left _ _).trans (hb.trans (by
      unfold threeOuterScore; rw [min_eq_left htrue]; exact le_max_left _ _))
  · have hj' : j<3*(m/4) := by omega
    have hcut : threeCut m j=j+1 := by unfold threeCut; omega
    have hb := single_high_anti (m:=m) (show 1≤p by linarith) (a:=j+1) (b:=a)
      (by omega) (by omega) (by omega)
    rw [hcut]
    exact (min_le_right _ _).trans (hb.trans (by
      unfold threeOuterScore; rw [min_eq_right (hnext hj')]; exact le_max_right _ _))

-- Safe global central bound: for m≤a≤3m/2, use one full pure
-- part and the equally split remaining mass. There is no assertion
-- that this central bound equals its minimum.
def threeCenterCap (p : ℝ) (m : ℕ) : ℝ :=
  F m p (m/4:ℕ) + F m p ((m/2+1)/2:ℕ)

lemma central_pair_candidate {p : ℝ} {m a : ℕ} (hp : 1≤p) (hm : 2≤m)
    (ha : m≤a) (ha' : 2*a≤3*m) :
    ∃ c,candidate p 3 m a c∧c≤threeCenterCap p m := by
  let b := a-m
  let d := b/2
  let z := (b+1)/2
  have hb : b≤m/2 := by omega
  have hzs : z+d=b := by dsimp [z,d]; omega
  have hr : a/m=1 := by
    exact div_exact (by omega : 0<m) (show b<m by omega) (show a=1*m+b by omega)
  have hdl : 2*d≤m := by dsimp [d]; omega
  have hzl : 2*z≤m := by dsimp [z]; omega
  let c := rowCost p 3 m a z d 0
  have hrow : rowOK 3 m a z d 0 := by
    unfold rowOK
    rw [hr]
    change 1<3 ∧ 2*z≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
      (1=0→d=0∧(0:ℕ)=0) ∧ (1>0→0<1) ∧ a=1*m+z+1*d+0 ∧ z+1*d+0<m
    exact ⟨by omega,hzl,hdl,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨c,Or.inl (Or.inr ⟨z,d,0,hrow,rfl⟩),?_⟩
  have hmono (x y : ℕ) (hxy : x≤y) (hy : 2*y≤m) : F m p x≤F m p y := by
    rcases eq_or_lt_of_le hxy with rfl|h
    · exact le_rfl
    · exact (low_strict hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hy)).le
  have hd' : F m p d≤F m p (m/4:ℕ) := hmono _ _ (by dsimp [d]; omega) (by omega)
  have hz' : F m p z≤F m p ((m/2+1)/2:ℕ) := hmono _ _ (by dsimp [z]; omega) (by omega)
  simp [c,rowCost,hr,threeCenterCap] <;> linarith

-- Native conditional exact finite theorem, two adjacent candidate shores.
-- The inequalities are mathematically checkable on exact real values.
theorem three_cross_exact {p : ℝ} {m j : ℕ} (hp : 6≤p) (hm : 2≤m)
    (hj0 : m/2≤j) (hj : j≤3*(m/4))
    (htrue : threeBalanced p m j≤F m p j)
    (hnext : j<3*(m/4)→F m p (j+1:ℕ)≤threeBalanced p m (j+1))
    (hend : F m p (3*(m/4):ℕ)≤threeBalanced p m (3*(m/4)))
    (hcenter : threeCenterCap p m≤threeCrossMaximum p m j) :
    maximumValue p 3 m=some (threeCrossMaximum p m j) := by
  let T := 3*(m/4)
  let C := threeCrossMaximum p m j
  have hcov (a : ℕ) (ha : a≤T) : threeOuterScore p m a≤C :=
    crossing_controls_every_outer hp (by omega) hj0 hj htrue hnext ha
  have hnorm (a : ℕ) (ha : a≤T) :
      candidate p 3 m a (threeOuterScore p m a) ∧
      ∀ c,candidate p 3 m a c→threeOuterScore p m a≤c := by
    have h := three_outer_exact hp (by omega : 0<m) ha
    have hmin : (values p 3 m a).min?=some (threeOuterScore p m a) := by
      simpa [minimumValue,show a≤3*m by omega] using h
    exact ⟨values_iff.mp (List.min?_eq_some_iff.mp hmin).1,
      fun c hc=>(List.min?_eq_some_iff.mp hmin).2 c (values_iff.mpr hc)⟩
  have hflip (a : ℕ) (ha : a≤3*m) (c : ℝ) :
      candidate p 3 m (3*m-a) c ↔ candidate p 3 m a c := by
    unfold candidate
    rw [show 3*m-(3*m-a)=a by omega,or_comm]
  apply maxValue_of_bounds (by omega) (show 1≤p by linarith)
  · intro a ha
    let b := min a (3*m-a)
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
    · exact ⟨_,htransfer _ (hnorm b h1).1,hcov b h1⟩
    · by_cases h2 : b<m
      · have hsingle := candidate_single (k:=3) (show 0<m by omega) (show 1≤p by linarith) hb'
        rw [Nat.mod_eq_of_lt h2] at hsingle
        have hanti := single_high_anti (show 1≤p by linarith) (a:=T) (b:=b)
          (by omega) (by omega) h2.le
        have hT : threeOuterScore p m T=F m p T := min_eq_right hend
        exact ⟨_,htransfer _ hsingle,hanti.trans (hT ▸ hcov T le_rfl)⟩
      · obtain ⟨c,hc,hbound⟩ := central_pair_candidate (show 1≤p by linarith) hm (by omega) hb
        exact ⟨c,htransfer c hc,hbound.trans hcenter⟩
  · have hcut : threeCut m j≤T := min_le_right _ _
    have hj' : j≤3*m := by omega
    have hc' : threeCut m j≤3*m := by omega
    rcases le_total (threeOuterScore p m j) (threeOuterScore p m (threeCut m j)) with h|h
    · refine ⟨threeCut m j,hc',?_⟩
      intro c hc
      change max (threeOuterScore p m j) (threeOuterScore p m (threeCut m j))≤c
      rw [max_eq_right h]
      exact (hnorm _ hcut).2 c hc
    · refine ⟨j,hj',?_⟩
      intro c hc
      change max (threeOuterScore p m j) (threeOuterScore p m (threeCut m j))≤c
      rw [max_eq_left h]
      exact (hnorm _ hj).2 c hc

-- Existence of a last true crossing, without assuming a real decision oracle.
lemma three_cross_exists {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 0<m)
    (hh : m/2≤3*(m/4)) :
    ∃ j, m/2≤j ∧ j≤3*(m/4) ∧ threeBalanced p m j≤F m p j ∧
      (j<3*(m/4)→F m p (j+1:ℕ)≤threeBalanced p m (j+1)) := by
  classical
  let S := (Finset.Icc (m/2) (3*(m/4))).filter
    (fun j => threeBalanced p m j≤F m p j)
  have hm0 : m/2∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl,hh⟩,?_⟩
    have h := threeBalanced_lower (x:=m/2) (y:=0) (z:=0)
      hp hm hh (by omega) (by omega) (by omega) (by omega)
    simpa [zero_cost (show 1≤p by linarith)] using h
  let j := S.max' ⟨_,hm0⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem S ⟨_,hm0⟩)
  have hJ := Finset.mem_Icc.mp hj.1
  refine ⟨j,hJ.1,hJ.2,hj.2,?_⟩
  intro hlt
  by_contra! hbad
  have hn : j+1∈S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hbad.le⟩
  have hb := Finset.le_max' S (j+1) hn
  change j+1≤j at hb
  omega

theorem three_exact_if_outer_witness {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 2≤m)
    (hh : m/2≤3*(m/4))
    (hend : F m p (3*(m/4):ℕ)≤threeBalanced p m (3*(m/4)))
    (hw : ∃ a≤3*(m/4), threeCenterCap p m≤threeOuterScore p m a) :
    ∃ j, m/2≤j ∧ j≤3*(m/4) ∧ threeBalanced p m j≤F m p j ∧
      (j<3*(m/4)→F m p (j+1:ℕ)≤threeBalanced p m (j+1)) ∧
      maximumValue p 3 m=some (threeCrossMaximum p m j) := by
  obtain ⟨j,hj0,hj,ht,hn⟩ := three_cross_exists hp (by omega) hh
  obtain ⟨a,ha,hw⟩ := hw
  exact ⟨j,hj0,hj,ht,hn,three_cross_exact hp hm hj0 hj ht hn hend
    (hw.trans (crossing_controls_every_outer hp (by omega) hj0 hj ht hn ha))⟩

#print axioms three_cross_exact
#print axioms three_exact_if_outer_witness
end
end SparsePartition.RealPower
