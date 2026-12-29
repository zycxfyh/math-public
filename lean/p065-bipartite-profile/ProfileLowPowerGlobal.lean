import ProfileLowPowerCenter

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

/-- Any feasible three-coordinate tuple provides an actual candidate no more expensive. -/
lemma lowPower_tuple_upper {m a u v w : ℕ} {p : ℝ} (hm:0<m) (hp:1≤p)
    (hu:u≤m) (hv:v≤m) (hw:w≤m) (hs:u+v+w=a) :
    ∃ c, candidate p 3 m a c ∧ c≤F m p u+F m p v+F m p w := by
  let q : Fin 3→ℕ := fun i=> if i=0 then u else if i=1 then v else w
  have hq : feasible m a q := by
    constructor
    · intro i
      fin_cases i <;> simp [q,hu,hv,hw]
    · simpa [Fin.sum_univ_three,q] using hs
  obtain ⟨c,hc,_,_,hall⟩ := exact_minimum (k:=3) hm hp (show a≤3*m by omega)
  have h := hall q hq
  exact ⟨c,hc,by simpa [cost,Fin.sum_univ_three,q,add_assoc] using h⟩

lemma lowPower_center_pure_upper {m : ℕ} {p : ℝ} : lowPowerCenter p m≤F m p (m/2:ℕ) := by
  unfold lowPowerCenter
  split
  · exact le_rfl
  · exact min_le_left _ _

lemma lowPower_center_prev_lower {m : ℕ} {p : ℝ} (hm:2≤m) (hp:1≤p) :
    F m p (m/2-1:ℕ)≤lowPowerCenter p m := by
  have hprev := lowPower_F_nat_mono (m:=m) hp (x:=m/2-1) (y:=m/2) (by omega) (by omega)
  have hnonneg : 0≤F m p 1 := Real.rpow_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast (show 1≤m by omega)))) _
  unfold lowPowerCenter
  split
  · exact hprev
  · exact le_min hprev (by linarith)

lemma lowPower_pure_cap {m b : ℕ} {p : ℝ} (hm:0<m) (hp:1≤p) (hb:b<m) :
    F m p b≤F m p (m/2:ℕ) := by
  by_cases h : 2*b≤m
  · exact lowPower_F_nat_mono hp (by omega) (by omega)
  · have ht : 2*(m-b)≤m := by omega
    have hh := lowPower_F_nat_mono (m:=m) hp (x:=m-b) (y:=m/2) (by omega) (by omega)
    rw [Nat.cast_sub hb.le,symmetry] at hh
    exact hh

lemma lowPower_other_outer {m b : ℕ} {p : ℝ} (hm:2≤m) (hp:1≤p)
    (he:m%2≠0) (hb:b<m) (h1:b≠m/2) (h2:b≠m/2+1) :
    F m p b≤lowPowerCenter p m := by
  suffices F m p b≤F m p (m/2-1:ℕ) from this.trans (lowPower_center_prev_lower hm hp)
  by_cases h : 2*b≤m
  · exact lowPower_F_nat_mono hp (by omega) (by omega)
  · have hh := lowPower_F_nat_mono (m:=m) hp (x:=m-b) (y:=m/2-1) (by omega) (by omega)
    rw [Nat.cast_sub hb.le,symmetry] at hh
    exact hh

lemma lowPower_center_min_candidate {p : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m) :
    candidate p 3 m (m+m/2) (lowPowerCenter p m) ∧
    ∀ d, candidate p 3 m (m+m/2) d → lowPowerCenter p m≤d := by
  have hc := lowPower_center_exact hp hp2 hm
  have hh : (values p 3 m (m+m/2)).min?=some (lowPowerCenter p m) := by
    simpa [minimumValue,show m+m/2≤3*m by omega] using hc
  exact ⟨values_iff.mp (List.min?_eq_some_iff.mp hh).1,
    fun d hd=>(List.min?_eq_some_iff.mp hh).2 d (values_iff.mpr hd)⟩

lemma lowPower_center_max_of_pure {p : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m)
    (hc:lowPowerCenter p m=F m p (m/2:ℕ)) :
    maximumValue p 3 m=some (lowPowerCenter p m) := by
  apply maxValue_of_bounds (by omega) hp
  · intro a ha
    refine ⟨_,candidate_single (by omega : 0<m) hp ha,?_⟩
    rw [hc]
    exact lowPower_pure_cap (by omega) hp (Nat.mod_lt _ (by omega))
  · exact ⟨m+m/2,by omega,(lowPower_center_min_candidate hp hp2 hm).2⟩

theorem lowPower_even_global {p : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m)
    (he:m%2=0) : maximumValue p 3 m=some (F m p (m/2:ℕ)) := by
  rw [←lowPower_center_even he]
  exact lowPower_center_max_of_pure hp hp2 hm (lowPower_center_even he)

lemma lowPower_central_upper {p : ℝ} {m a : ℕ} (hp:1≤p) (hm:2≤m)
    (ha:m≤a) (hb:a≤m+m/2) :
    ∃ d,candidate p 3 m a d∧d≤lowPowerCenter p m := by
  obtain ⟨x,y,hxy,hc⟩ := lowPower_center_witness (m:=m) hp
  let r := a-m
  let u := min r x
  let v := r-u
  have hu : u≤x := min_le_right _ _
  have hv : v≤y := by dsimp [v,u,r]; omega
  obtain ⟨c,hc',hcost⟩ := lowPower_tuple_upper (by omega : 0<m) hp
    (u:=u) (v:=v) (w:=m) (by omega) (by omega) le_rfl (by dsimp [u,v,r]; omega : u+v+m=a)
  have h := add_le_add (lowPower_F_nat_mono hp hu (by omega : 2*x≤m))
    (lowPower_F_nat_mono hp hv (by omega : 2*y≤m))
  refine ⟨c,hc',hcost.trans ?_⟩
  rw [full_cost m hp,add_zero,←hc]
  exact h

lemma lowPower_half_outer_upper {p : ℝ} {m : ℕ} (hp:1≤p) (hm:2≤m) :
    ∃ d,candidate p 3 m (m/2) d∧d≤lowPowerCenter p m := by
  obtain ⟨x,y,hxy,hc⟩ := lowPower_center_witness (m:=m) hp
  obtain ⟨d,hd,h⟩ := lowPower_tuple_upper (by omega : 0<m) hp
    (u:=x) (v:=y) (w:=0) (by omega) (by omega) (by omega) (by omega : x+y+0=m/2)
  exact ⟨d,hd,by simpa [Nat.cast_zero,zero_cost hp,hc] using h⟩

/-- All smaller shores except h+1 are dominated by the exact central value. -/
lemma lowPower_odd_upper {p : ℝ} {m a : ℕ} (hp:1≤p) (hm:2≤m)
    (he:m%2≠0) (ha:a≤m+m/2) (hex:a≠m/2+1) :
    ∃ d,candidate p 3 m a d∧d≤lowPowerCenter p m := by
  by_cases h : m≤a
  · exact lowPower_central_upper hp hm h ha
  by_cases h' : a=m/2
  · rw [h']
    exact lowPower_half_outer_upper hp hm
  have hc := candidate_single (k:=3) (by omega : 0<m) hp (show a≤3*m by omega)
  rw [Nat.mod_eq_of_lt (by omega : a<m)] at hc
  exact ⟨_,hc,lowPower_other_outer hm hp he (by omega) h' hex⟩

/-- Exact two-shore reduction for every odd part size and real 1 ≤ p ≤ 2. -/
theorem lowPower_odd_global {p c : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m)
    (he:m%2≠0) (hc:minimumValue p 3 m (m/2+1)=some c) :
    maximumValue p 3 m=some (max (lowPowerCenter p m) c) := by
  have hm' : m/2+1≤3*m := by omega
  have hmin : (values p 3 m (m/2+1)).min?=some c := by
    simpa [minimumValue,hm'] using hc
  have hpair := lowPower_center_min_candidate hp hp2 hm
  have hcand := values_iff.mp (List.min?_eq_some_iff.mp hmin).1
  have hclower : ∀ d,candidate p 3 m (m/2+1) d→c≤d :=
    fun d hd=>(List.min?_eq_some_iff.mp hmin).2 d (values_iff.mpr hd)
  apply maxValue_of_bounds (by omega) hp
  · intro a ha
    let b := min a (3*m-a)
    have hb : b≤m+m/2 := by dsimp [b]; omega
    have htransfer (d : ℝ) (hd : candidate p 3 m b d) : candidate p 3 m a d := by
      by_cases h : a≤3*m-a
      · simpa [show b=a from min_eq_left h] using hd
      · have he' : b=3*m-a := min_eq_right (by omega)
        rw [he'] at hd
        unfold candidate at hd ⊢
        rw [show 3*m-(3*m-a)=a by omega,or_comm] at hd
        exact hd
    by_cases hb' : b=m/2+1
    · exact ⟨c,htransfer c (by simpa [hb'] using hcand),le_max_right _ _⟩
    · obtain ⟨d,hd,hdu⟩ := lowPower_odd_upper hp hm he hb hb'
      exact ⟨d,htransfer d hd,hdu.trans (le_max_left _ _)⟩
  · rcases le_total c (lowPowerCenter p m) with h|h
    · rw [max_eq_left h]
      exact ⟨m+m/2,by omega,hpair.2⟩
    · rw [max_eq_right h]
      exact ⟨m/2+1,by omega,hclower⟩

#print axioms lowPower_even_global
#print axioms lowPower_odd_global
end
end SparsePartition.RealPower
