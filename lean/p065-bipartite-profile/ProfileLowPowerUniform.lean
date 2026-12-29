import ProfileLowPowerGateScalar

namespace SparsePartition.RealPower
noncomputable section

def lowPowerMass (h : ℕ) : ℝ := (h:ℝ)*(h+1)

lemma lowPower_mass_pos {h : ℕ} (hh:69≤h) : 0<lowPowerMass h := by
  unfold lowPowerMass
  exact mul_pos (by exact_mod_cast (show 0<h by omega)) (by positivity)

lemma lowPower_odd_pure_scale (p : ℝ) (h : ℕ) :
    F (2*h+1:ℕ) p h=(lowPowerMass h)^p := by
  unfold F lowPowerMass g
  push_cast
  congr 1 <;> ring

lemma lowPower_odd_pair_scale {p : ℝ} {h : ℕ} (hh:69≤h) :
    F (2*h+1:ℕ) p 1+F (2*h+1:ℕ) p (h-1:ℕ)=
      ((2/((h:ℝ)+1))^p+(1-2/lowPowerMass h)^p)*(lowPowerMass h)^p := by
  have hL := lowPower_mass_pos hh
  have hh1 : 0<(h:ℝ)+1 := by positivity
  have hL2 : 2≤lowPowerMass h := by
    unfold lowPowerMass
    have hh' : (69:ℝ)≤h := by exact_mod_cast hh
    nlinarith only [hh',mul_nonneg (show 0≤(h:ℝ) by positivity) (show 0≤(h:ℝ)-69 by linarith)]
  have hleft : g (2*h+1:ℕ) 1=(2/((h:ℝ)+1))*lowPowerMass h := by
    unfold g lowPowerMass
    push_cast
    field_simp
    ring
  have hright : g (2*h+1:ℕ) (h-1:ℕ)=(1-2/lowPowerMass h)*lowPowerMass h := by
    unfold g lowPowerMass
    push_cast [Nat.cast_sub (show 1≤h by omega)]
    field_simp
    ring
  unfold F
  rw [hleft,hright,Real.mul_rpow (by positivity : 0≤2/((h:ℝ)+1)) hL.le,
    Real.mul_rpow (sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by simpa using hL2))) hL.le]
  ring

lemma lowPower_odd_gate_pure {h : ℕ} {p : ℝ} (hh:69≤h) (hp:1≤p) (hp0:p≤lowPowerP0) :
    lowPowerCenter p (2*h+1)=F (2*h+1:ℕ) p h := by
  have hscalar := lowPower_gate_lower_scalar (h:=(h:ℝ)) (by exact_mod_cast hh) hp hp0
  change 1≤(2/((h:ℝ)+1))^p+(1-2/lowPowerMass h)^p at hscalar
  rw [lowPower_center_odd (by omega : 2≤h),min_eq_left]
  rw [lowPower_odd_pure_scale,lowPower_odd_pair_scale hh]
  simpa using mul_le_mul_of_nonneg_right hscalar (Real.rpow_nonneg (lowPower_mass_pos hh).le p)

lemma lowPower_odd_gate_floor {h : ℕ} {p : ℝ} (hh:69≤h) (hp:1≤p) (hp2:p≤2) :
    (999/1000:ℝ)*(lowPowerMass h)^p < lowPowerCenter p (2*h+1) := by
  have hscale := Real.rpow_pos_of_pos (lowPower_mass_pos hh) p
  have hscalar := lowPower_gate_center_floor (h:=(h:ℝ)) (by exact_mod_cast hh) hp hp2
  change (999/1000:ℝ)<(1-2/lowPowerMass h)^p at hscalar
  rw [lowPower_center_odd (by omega : 2≤h),lowPower_odd_pure_scale,lowPower_odd_pair_scale hh]
  apply lt_min
  · nlinarith only [hscale]
  · have hsum : (999/1000:ℝ)<(2/((h:ℝ)+1))^p+(1-2/lowPowerMass h)^p :=
      lt_of_lt_of_le hscalar (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))
    exact mul_lt_mul_of_pos_right hsum hscale

/-- Rounded three quotas each fit the 4/7 normalized edge bound. -/
lemma lowPower_rounded_edge_bound {h x : ℕ} (hh:69≤h) (hx:3*x≤h+3) :
    g (2*h+1:ℕ) x≤(4/7:ℝ)*lowPowerMass h := by
  have hh' : (69:ℝ)≤h := by exact_mod_cast hh
  have hx' : 3*(x:ℝ)≤(h:ℝ)+3 := by exact_mod_cast hx
  have hx0 : 0≤(x:ℝ) := by positivity
  unfold g lowPowerMass
  push_cast
  have h1 := mul_nonneg (show 0≤((h:ℝ)+3)/3-x by linarith)
    (show 0≤2*(h:ℝ)+1-(((h:ℝ)+3)/3+x) by linarith)
  have h2 := mul_nonneg (show 0≤(h:ℝ) by positivity) (show 0≤(h:ℝ)-69 by linarith)
  nlinarith only [h1,h2]

lemma lowPower_rounded_cost_bound {h x : ℕ} {p : ℝ} (hh:69≤h) (hp0:lowPowerP0≤p)
    (hx:3*x≤h+3) : F (2*h+1:ℕ) p x≤(4/7:ℝ)^lowPowerP0*(lowPowerMass h)^p := by
  have hp : 0≤p := by linarith [show 0≤lowPowerP0 by norm_num [lowPowerP0]]
  have hx0 : 0≤g (2*h+1:ℕ) x := mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast (show x≤2*h+1 by omega)))
  unfold F
  calc
    _≤((4/7:ℝ)*lowPowerMass h)^p := Real.rpow_le_rpow hx0 (lowPower_rounded_edge_bound hh hx) hp
    _=(4/7:ℝ)^p*(lowPowerMass h)^p := Real.mul_rpow (by norm_num) (lowPower_mass_pos hh).le
    _≤_ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp0)
      (Real.rpow_nonneg (lowPower_mass_pos hh).le _)

lemma lowPower_round_three_witness (h : ℕ) :
    ∃ x y z : ℕ, x+y+z=h+1 ∧ 3*x≤h+3 ∧ 3*y≤h+3 ∧ 3*z≤h+3 := by
  let d := (h+1)/3
  let e := (h+1)%3
  have he : e=0∨e=1∨e=2 := by dsimp [e]; omega
  have hs : h+1=3*d+e := by dsimp [d,e]; omega
  rcases he with he|he|he
  · exact ⟨d,d,d,by omega,by omega,by omega,by omega⟩
  · exact ⟨d,d,d+1,by omega,by omega,by omega,by omega⟩
  · exact ⟨d,d+1,d+1,by omega,by omega,by omega,by omega⟩

lemma lowPower_odd_gate_outer {h : ℕ} {p : ℝ} (hh:69≤h) (hp:1≤p) (hp2:p≤2)
    (hp0:lowPowerP0≤p) :
    ∃ c,candidate p 3 (2*h+1) (h+1) c∧c<lowPowerCenter p (2*h+1) := by
  obtain ⟨x,y,z,hs,hx,hy,hz⟩ := lowPower_round_three_witness h
  obtain ⟨c,hc,hle⟩ := lowPower_tuple_upper (m:=2*h+1) (by omega) hp
    (u:=x) (v:=y) (w:=z) (by omega) (by omega) (by omega) hs
  have hsum := add_le_add (add_le_add (lowPower_rounded_cost_bound hh hp0 hx)
    (lowPower_rounded_cost_bound hh hp0 hy)) (lowPower_rounded_cost_bound hh hp0 hz)
  have hscale := Real.rpow_pos_of_pos (lowPower_mass_pos hh) p
  have hstrict := mul_lt_mul_of_pos_right lowPower_gate_upper_scalar hscale
  have hfloor := lowPower_odd_gate_floor hh hp hp2
  refine ⟨c,hc,?_⟩
  linarith only [hle,hsum,hstrict,hfloor]

/-- Uniform exact maximum for all real 1 ≤ p ≤ 2 and all odd m=2h+1≥139. -/
theorem lowPower_odd_large_global {h : ℕ} {p : ℝ} (hh:69≤h) (hp:1≤p) (hp2:p≤2) :
    maximumValue p 3 (2*h+1)=some (lowPowerCenter p (2*h+1)) := by
  by_cases hc : p≤lowPowerP0
  · apply lowPower_center_max_of_pure hp hp2 (by omega)
    rw [show (2*h+1)/2=h by omega]
    exact lowPower_odd_gate_pure hh hp hc
  · obtain ⟨d,hd,hdlt⟩ := lowPower_odd_gate_outer hh hp hp2 (le_of_not_ge hc)
    obtain ⟨c,hmin,_,_⟩ := native_minimum (k:=3) (m:=2*h+1) (a:=h+1)
      (by omega) hp (by omega)
    have hmin' : (values p 3 (2*h+1) (h+1)).min?=some c := by
      simpa [minimumValue,show h+1≤3*(2*h+1) by omega] using hmin
    have hcle : c≤d := (List.min?_eq_some_iff.mp hmin').2 d (values_iff.mpr hd)
    have hmin'' : minimumValue p 3 (2*h+1) ((2*h+1)/2+1)=some c := by
      simpa only [show (2*h+1)/2=h by omega] using hmin
    have h := lowPower_odd_global hp hp2 (by omega : 2≤2*h+1) (by omega : (2*h+1)%2≠0) hmin''
    simpa only [max_eq_left (hcle.trans hdlt.le)] using h

#print axioms lowPower_odd_gate_outer
#print axioms lowPower_odd_large_global
end
end SparsePartition.RealPower
