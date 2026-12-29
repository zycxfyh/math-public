import ProfileGeneralKMiddle
namespace SparsePartition.RealPower
noncomputable section

lemma general_balanced_multiple {p : ℝ} {k m q : ℕ} (hk : 0<k) :
    generalBalancedScore p m k (k*q)=(k:ℝ)*F m p q := by
  simp [generalBalancedScore,Nat.mul_div_cancel_left q hk]

lemma general_balanced_step {p : ℝ} {k m a q : ℕ} (hp : 1≤p) (hk : 0<k)
    (hq : 2*q≤m) (ha : a<k*q) : generalBalancedScore p m k a≤generalBalancedScore p m k (a+1) := by
  let d:=a/k
  let e:=a%k
  have he : e<k := Nat.mod_lt _ hk
  have hmass : e+k*d=a := Nat.mod_add_div a k
  have hdq : d<q := by
    by_contra! h
    have H := Nat.mul_le_mul_left k h
    omega
  have hF := general_cost_low_mono (p:=p) hp (show d≤d+1 by omega) (show 2*(d+1)≤m by omega)
  by_cases he' : e+1<k
  · have hn : a+1=k*d+(e+1) := by omega
    have hD : (a+1)/k=d := div_exact hk he' (by simpa [Nat.mul_comm] using hn)
    have hE : (a+1)%k=e+1 := by
      have h := Nat.mod_add_div (a+1) k
      rw [hD] at h
      omega
    change ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)≤generalBalancedScore p m k (a+1)
    unfold generalBalancedScore
    rw [hD,hE,Nat.cast_sub he.le,Nat.cast_sub he'.le,Nat.cast_add,Nat.cast_one]
    simp only [Nat.cast_add,Nat.cast_one] at hF ⊢
    nlinarith only [hF]
  · have heK : e+1=k := by omega
    have hn : a+1=k*(d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    rw [hn,general_balanced_multiple hk]
    change ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)≤(k:ℝ)*F m p (d+1:ℕ)
    have hce : (e:ℝ)+1=k := by exact_mod_cast heK
    have h1 : k-e=1 := by omega
    rw [h1,Nat.cast_one,one_mul]
    nlinarith only [hF,congrArg (fun x:ℝ=>x*F m p (d+1:ℕ)) hce]

lemma general_balanced_monotone {p : ℝ} {k m a b q : ℕ} (hp : 1≤p) (hk : 0<k)
    (hq : 2*q≤m) (hab : a≤b) (hb : b≤k*q) : generalBalancedScore p m k a≤generalBalancedScore p m k b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases h : a=b+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (general_balanced_step hp hk hq (by omega))

lemma general_cross_exists {p v h : ℝ} {k m q : ℕ} (hp : 3≤p) (hk : 2≤k) (hm : 0<m)
    (hT : k*q<m) (hq : 2*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter)
    (hvh : v≤h) (hh : h≤half) (ht : tangent p v h≤F 1 p h) (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hmid : m/2≤k*q) :
    ∃ j, m/2≤j ∧ j≤k*q ∧ generalBalancedScore p m k j≤F m p j ∧
      (j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) := by
  classical
  let S := (Finset.Icc (m/2) (k*q)).filter (fun j=>generalBalancedScore p m k j≤F m p j)
  have hdiv : (m/2)/m=0 := Nat.div_eq_of_lt (by omega)
  have hrow : rowOK k m (m/2) (m/2) 0 0 := by
    unfold rowOK
    rw [hdiv]
    simp only [Nat.sub_zero,Nat.zero_mul,zero_add,Nat.mul_zero,add_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by trivial,by omega⟩
  have hstart : generalBalancedScore p m k (m/2)≤F m p (m/2:ℕ) := by
    have H := general_primary_row_lower hp hk hm hmid (by omega : m/2<m) hq hqv hv hvh hh ht hlarge hrow
    simpa [rowCost,hdiv,zero_cost (show 1≤p by linarith)] using H
  have hm0 : m/2∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hmid⟩,hstart⟩
  let j := S.max' ⟨_,hm0⟩
  have hJ := Finset.mem_filter.mp (Finset.max'_mem S ⟨_,hm0⟩)
  have hJ' := Finset.mem_Icc.mp hJ.1
  refine ⟨j,hJ'.1,hJ'.2,hJ.2,?_⟩
  intro hlt
  by_contra! hbad
  have hn : j+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hbad.le⟩
  have H := Finset.le_max' S (j+1) hn
  change j+1≤j at H
  omega

def generalCut (k q j : ℕ) : ℕ := min (j+1) (k*q)
def generalOuterMaximum (p : ℝ) (k m q j : ℕ) : ℝ :=
  max (generalOuterScore p k m j) (generalOuterScore p k m (generalCut k q j))

lemma general_cross_controls {p : ℝ} {k m q j a : ℕ} (hp : 3≤p) (hk : 0<k)
    (hT : k*q<m) (hq : 2*q≤m) (hj0 : m/2≤j) (hj : j≤k*q)
    (htrue : generalBalancedScore p m k j≤F m p j)
    (hnext : j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1))
    (ha : a≤k*q) :
    generalOuterScore p k m a≤generalOuterMaximum p k m q j := by
  unfold generalOuterMaximum
  by_cases haj : a≤j
  · have H := general_balanced_monotone (show 1≤p by linarith) hk hq haj hj
    exact (min_le_left _ _).trans (H.trans (by
      unfold generalOuterScore; rw [min_eq_left htrue]; exact le_max_left _ _))
  · have hj' : j<k*q := by omega
    have hcut : generalCut k q j=j+1 := by unfold generalCut; omega
    have H := single_high_anti (m:=m) (show 1≤p by linarith) (a:=j+1) (b:=a)
      (by omega) (by omega) (by omega)
    rw [hcut]
    exact (min_le_right _ _).trans (H.trans (by
      unfold generalOuterScore; rw [min_eq_right (hnext hj')]; exact le_max_right _ _))

/-- True finite maximum under the explicit middle dominance gate.
No global extremum or center assumption enters the original minimum API. -/
theorem general_cross_exact {p v h : ℝ} {k m q j : ℕ}
    (hp : 3≤p) (hk : 4≤k) (hm : 0<m) (hT : k*q<m) (hq : 2*q≤m)
    (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hj0 : m/2≤j) (hj : j≤k*q)
    (htrue : generalBalancedScore p m k j≤F m p j)
    (hnext : j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1))
    (hend : F m p (k*q:ℕ)≤generalBalancedScore p m k (k*q))
    (hMiddle : partScale p m*(generalMiddleCap p k+((k:ℝ)-1)*p/m)≤generalOuterMaximum p k m q j) :
    maximumValue p k m=some (generalOuterMaximum p k m q j) := by
  let T:=k*q
  let O:=generalOuterMaximum p k m q j
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
  have hcov (a : ℕ) (ha : a≤T) : generalOuterScore p k m a≤O :=
    general_cross_controls hp (by omega) hT hq hj0 hj htrue hnext ha
  have hout (a : ℕ) (ha : a≤T) : (values p k m a).min?=some (generalOuterScore p k m a) := by
    simpa [minimumValue,show a≤k*m by omega] using
      general_outer_minimum hp (by omega) hm ha (by omega) hq hqv hv hvh hh ht hlarge
  have hnorm (a : ℕ) (ha : a≤T) :
      candidate p k m a (generalOuterScore p k m a) ∧
      ∀ c,candidate p k m a c→ generalOuterScore p k m a≤c :=
    ⟨values_iff.mp (List.min?_eq_some_iff.mp (hout a ha)).1,
      fun c hc=>(List.min?_eq_some_iff.mp (hout a ha)).2 c (values_iff.mpr hc)⟩
  have hflip (a : ℕ) (ha : a≤k*m) (c : ℝ) : candidate p k m (k*m-a) c↔candidate p k m a c := by
    unfold candidate
    rw [show k*m-(k*m-a)=a by omega,or_comm]
  change maximumValue p k m=some O
  apply maxValue_of_bounds hm (show 1≤p by linarith)
  · intro a ha
    let b:=min a (k*m-a)
    have hb : 2*b≤k*m := by dsimp [b]; omega
    have hb' : b≤k*m := by omega
    have htransfer : ∀ c,candidate p k m b c→candidate p k m a c := by
      intro c hc
      by_cases h : a≤k*m-a
      · have he : b=a := min_eq_left h
        rwa [he] at hc
      · have he : b=k*m-a := min_eq_right (by omega)
        rw [he] at hc
        exact (hflip a ha c).mp hc
    by_cases h1 : b≤T
    · exact ⟨_,htransfer _ (hnorm b h1).1,hcov b h1⟩
    · by_cases h2 : b<m
      · have hsingle := candidate_single (k:=k) hm (show 1≤p by linarith) hb'
        rw [Nat.mod_eq_of_lt h2] at hsingle
        have hanti := single_high_anti (show 1≤p by linarith) (a:=T) (b:=b)
          (by omega) (by omega) h2.le
        have he : generalOuterScore p k m T=F m p T := min_eq_right hend
        exact ⟨_,htransfer _ hsingle,hanti.trans (he ▸ hcov T le_rfl)⟩
      · obtain ⟨c,hc,hbound⟩ := general_middle_upper hp hk hm (by omega : m≤b) hb
        have hmval : (values p k m b).min?=some c := by simpa [minimumValue,hb'] using hc
        exact ⟨c,htransfer c (values_iff.mp (List.min?_eq_some_iff.mp hmval).1),hbound.trans hMiddle⟩
  · have hcut : generalCut k q j≤T := min_le_right _ _
    rcases le_total (generalOuterScore p k m j) (generalOuterScore p k m (generalCut k q j)) with h|h
    · refine ⟨generalCut k q j,by omega,?_⟩
      intro c hc
      change max (generalOuterScore p k m j) (generalOuterScore p k m (generalCut k q j))≤c
      rw [max_eq_right h]
      exact (hnorm _ hcut).2 c hc
    · refine ⟨j,by omega,?_⟩
      intro c hc
      change max (generalOuterScore p k m j) (generalOuterScore p k m (generalCut k q j))≤c
      rw [max_eq_left h]
      exact (hnorm _ hj).2 c hc

#print axioms general_balanced_monotone
#print axioms general_cross_exists
#print axioms general_cross_controls
#print axioms general_cross_exact
end
end SparsePartition.RealPower
