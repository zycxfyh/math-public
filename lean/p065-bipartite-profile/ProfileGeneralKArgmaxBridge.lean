import ProfileGeneralKArgmaxStrict

namespace SparsePartition.RealPower
noncomputable section

/-- Exact increment of the already verified balanced score. This exposes
strictness without strengthening the prior monotonicity theorem by fiat. -/
lemma general_argmax_increment {p : ℝ} {k m a : ℕ} (hk:0<k) :
    generalBalancedScore p m k (a+1)=generalBalancedScore p m k a+
      (F m p ((a/k+1:ℕ):ℝ)-F m p (a/k:ℕ)) := by
  let d:=a/k
  let e:=a%k
  have he : e<k := Nat.mod_lt _ hk
  have hmass : e+k*d=a := Nat.mod_add_div a k
  by_cases he' : e+1<k
  · have hn : a+1=k*d+(e+1) := by omega
    have hD : (a+1)/k=d := div_exact hk he' (by simpa [Nat.mul_comm] using hn)
    have hE : (a+1)%k=e+1 := by
      have h := Nat.mod_add_div (a+1) k
      rw [hD] at h
      omega
    change generalBalancedScore p m k (a+1)=
      ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)+
      (F m p (d+1:ℕ)-F m p d)
    unfold generalBalancedScore
    rw [hD,hE,Nat.cast_sub he.le,Nat.cast_sub he'.le,Nat.cast_add,Nat.cast_one]
    ring
  · have heK : e+1=k := by omega
    have hn : a+1=k*(d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    rw [hn,general_balanced_multiple hk]
    change (k:ℝ)*F m p (d+1:ℕ)=
      ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)+
      (F m p (d+1:ℕ)-F m p d)
    have h1 : k-e=1 := by omega
    rw [h1,Nat.cast_one,one_mul]
    have hce : (e:ℝ)+1=k := by exact_mod_cast heK
    rw [←hce]
    ring

lemma general_argmax_high_strict {p : ℝ} {m a b : ℕ} (hp:1≤p)
    (ha:m<2*a) (hab:a<b) (hb:b≤m) : F m p b<F m p a := by
  have haR : (m:ℝ)<2*(a:ℝ) := by exact_mod_cast ha
  have habR : (a:ℝ)<b := by exact_mod_cast hab
  have hprod := mul_neg_of_pos_of_neg (show 0<(b:ℝ)-a by linarith)
    (show (m:ℝ)-a-b<0 by linarith)
  have hg : g m b<g m a := by unfold g; nlinarith only [hprod]
  have hb0 : 0≤g m b := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hb))
  exact Real.rpow_lt_rpow hb0 hg (by linarith)

/-- Actual native minimum at any low-mass shore is no higher than its
single residual quota, using the accepted candidate and minimum API. -/
lemma general_argmax_single_bound {p : ℝ} {k m a : ℕ} (hp:1≤p) (hm:0<m)
    (ha:a≤k*m) (ha':a<m) : ∃ c,minimumValue p k m a=some c ∧ c≤F m p a := by
  have hsingle := candidate_single (k:=k) hm hp ha
  rw [Nat.mod_eq_of_lt ha'] at hsingle
  obtain ⟨c,hc,hmin,_,_⟩ := exact_minimum hm hp ha
  refine ⟨c,?_,hmin _ hsingle⟩
  have he : (values p k m a).min?=some c := List.min?_eq_some_iff.mpr
    ⟨values_iff.mpr hc,fun d hd=>hmin d (values_iff.mp hd)⟩
  simpa [minimumValue,ha] using he

/-- Upgrade a known crossing's existence to the precise last crossing,
without rerunning the original primary-row existence argument. -/
lemma general_argmax_last_cross {p : ℝ} {k m q : ℕ}
    (hne : ∃ b,m/2≤b ∧ b≤k*q ∧ generalBalancedScore p m k b≤F m p b) :
    ∃ j, m/2≤j ∧ j≤k*q ∧ generalBalancedScore p m k j≤F m p j ∧
      (j<k*q → F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      (∀ b, m/2≤b → b≤k*q → generalBalancedScore p m k b≤F m p b → b≤j) := by
  classical
  let S := (Finset.Icc (m/2) (k*q)).filter (fun j=>generalBalancedScore p m k j≤F m p j)
  obtain ⟨b,hb0,hbT,hbB⟩ := hne
  have hS : b∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb0,hbT⟩,hbB⟩
  let j := S.max' ⟨b,hS⟩
  have hJ := Finset.mem_filter.mp (Finset.max'_mem S ⟨b,hS⟩)
  have hJJ := Finset.mem_Icc.mp hJ.1
  refine ⟨j,hJJ.1,hJJ.2,hJ.2,?_,?_⟩
  · intro hlt
    by_contra! hbad
    have hnew : j+1∈S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hbad.le⟩
    have H := Finset.le_max' S (j+1) hnew
    change j+1≤j at H
    omega
  · intro a ha0 haT haB
    exact Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha0,haT⟩,haB⟩)

/-- Symmetry of the actual finite candidate minimum, not a heuristic of the scores. -/
lemma general_argmax_flip {p c : ℝ} {k m a : ℕ} (ha:a≤k*m) :
    minimumValue p k m a=some c ↔ minimumValue p k m (k*m-a)=some c := by
  have ho : k*m-a≤k*m := by omega
  have hmem (d : ℝ) : d∈values p k m a ↔ d∈values p k m (k*m-a) := by
    rw [values_iff,values_iff]
    unfold candidate
    rw [show k*m-(k*m-a)=a by omega,or_comm]
  simp only [minimumValue,if_pos ha,if_pos ho,List.min?_eq_some_iff]
  constructor <;> rintro ⟨hm,hmin⟩
  · exact ⟨(hmem c).mp hm,fun d hd=>hmin d ((hmem d).mpr hd)⟩
  · exact ⟨(hmem c).mpr hm,fun d hd=>hmin d ((hmem d).mp hd)⟩

#print axioms general_argmax_increment
#print axioms general_argmax_high_strict
#print axioms general_argmax_single_bound
#print axioms general_argmax_last_cross
#print axioms general_argmax_flip
end
end SparsePartition.RealPower
