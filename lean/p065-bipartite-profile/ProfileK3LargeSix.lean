import ProfileK3GapSix
import Mathlib.Algebra.Order.Floor.Semiring

namespace SparsePartition.RealPower
noncomputable section
open Set

lemma unit_cost_lipschitz {p x y : ℝ} (hp : 6≤p)
    (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    F 1 p x ≤ F 1 p y + p*|x-y| := by
  have hd (z : ℝ) (hz : 0≤z) (hz' : z≤1) : |D 1 p z|≤p := by
    have hg : 0≤g 1 z := g_nonneg_norm hz hz'
    have hg' : g 1 z≤1 := by unfold g; nlinarith
    have he : g 1 z ^ (p-1)≤1 := by
      have h := Real.rpow_le_rpow hg hg' (show 0≤p-1 by linarith)
      simpa using h
    have ht : |1-2*z|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold D
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤p by linarith),abs_of_nonneg (Real.rpow_nonneg hg _)]
    calc
      _ ≤ 1*p*1 := mul_le_mul (mul_le_mul_of_nonneg_right ht (by linarith)) he
        (Real.rpow_nonneg hg _) (by linarith)
      _ = _ := by ring
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨z,hz,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hD := (abs_le.mp (hd z (by linarith [hz.1]) (by linarith [hz.2]))).1
    rw [he] at hD
    have hh := (le_div_iff₀ (sub_pos.mpr h)).mp hD
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)]
    linarith
  · rw [sub_self,abs_zero,mul_zero,add_zero]
  · obtain ⟨z,hz,he⟩ := normalized_mvt (show 1≤p by linarith) h
    have hD := (abs_le.mp (hd z (by linarith [hz.1]) (by linarith [hz.2]))).2
    rw [he] at hD
    have hh := (div_le_iff₀ (sub_pos.mpr h)).mp hD
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    linarith

def partScale (p : ℝ) (m : ℕ) : ℝ := ((m:ℝ)*m)^p
lemma partScale_pos {p : ℝ} {m : ℕ} (hm : 0<m) : 0<partScale p m :=
  Real.rpow_pos_of_pos (by positivity) _

lemma normalized_cost {m x : ℕ} {p : ℝ} (hm : 0<m) (hx : x≤m) :
    F m p x = partScale p m * F 1 p ((x:ℝ)/m) :=
  scale_F (by exact_mod_cast hm) (by positivity) (by exact_mod_cast hx)

lemma sigma_gate_compare {p s : ℝ} (hp : 6≤p)
    (hs : sigmaSix p≤s) (hs' : s≤1) :
    F 1 p s≤3*F 1 p (s/3) := by
  obtain ⟨hα,hα'⟩ := alphaSix_bounds hp
  obtain ⟨hσ,_⟩ := sigmaSix_bounds hp
  have hs0 : 0≤s := by linarith [show half=(1:ℝ)/2 from rfl]
  have hden : 0<9-alphaSix p := by linarith
  have he := (div_le_iff₀ hden).mp (show (9-3*alphaSix p)/(9-alphaSix p)≤s from hs)
  have he' : 0≤(alphaSix p*(s/3)*(1-s/3)-s*(1-s)) := by
    have hmul := mul_nonneg hs0 (show 0≤s*(9-alphaSix p)-(9-3*alphaSix p) by linarith)
    nlinarith only [hmul]
  have hg : g 1 s≤alphaSix p*g 1 (s/3) := by unfold g; linarith
  unfold F
  have hh := Real.rpow_le_rpow (g_nonneg_norm hs0 hs') hg (show 0≤p by linarith)
  rw [Real.mul_rpow (by linarith : 0≤alphaSix p) (g_nonneg_norm (by linarith) (by linarith)),
    alphaSix_pow hp] at hh
  exact hh

lemma threeBalanced_multiple (p : ℝ) (m d : ℕ) :
    threeBalanced p m (3*d)=3*F m p d := by
  simp [threeBalanced,show 3*d/3=d by omega,show 3*d%3=0 by omega]

lemma outer_endpoint_gate {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 0<m)
    (hsize : 1≤(quarter-sigmaSix p/3)*(m:ℝ)) :
    F m p (3*(m/4):ℕ)≤threeBalanced p m (3*(m/4)) := by
  let q := m/4
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hq : 4*q≤m := by omega
  have hqR : 4*(q:ℝ)≤m := by exact_mod_cast hq
  have hqR' : (m:ℝ)≤4*(q:ℝ)+3 := by exact_mod_cast (show m≤4*q+3 by omega)
  have hs : sigmaSix p≤(3*(q:ℝ))/m := by
    apply (le_div_iff₀ hmR).mpr
    unfold quarter at hsize
    linarith
  have hs' : (3*(q:ℝ))/m≤1 := (div_le_iff₀ hmR).mpr (by linarith)
  have h := sigma_gate_compare hp hs hs'
  have he : ((3*(q:ℝ))/m)/3=(q:ℝ)/m := by ring
  rw [he] at h
  change F m p (3*q:ℕ)≤threeBalanced p m (3*q)
  rw [threeBalanced_multiple,normalized_cost hm (show 3*q≤m by omega),normalized_cost hm (show q≤m by omega)]
  push_cast
  have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=p) hm).le
  linarith only [hh]

lemma outer_floor_witness {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 0<m) :
    ∃ a≤3*(m/4),
      partScale p m*(F 1 p (sigmaSix p)-3*p/m)≤threeOuterScore p m a := by
  let d := ⌊sigmaSix p*(m:ℝ)/3⌋₊
  let a := 3*d
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hσ,hσ'⟩ := sigmaSix_bounds hp
  have hσ0 : 0<sigmaSix p := by linarith [show half=(1:ℝ)/2 from rfl]
  have hd : (d:ℝ)≤sigmaSix p*(m:ℝ)/3 := Nat.floor_le (by positivity)
  have hd' : sigmaSix p*(m:ℝ)/3<(d:ℝ)+1 := Nat.lt_floor_add_one _
  have hdq : d≤m/4 := by
    have h := mul_lt_mul_of_pos_right hσ' hmR
    have h4 : 4*(d:ℝ)≤m := by linarith
    have hn : 4*d≤m := by exact_mod_cast h4
    omega
  have ha : a≤3*(m/4) := by dsimp [a]; omega
  have hdm : d≤m := by omega
  have ham : a≤m := by omega
  have hdR : (d:ℝ)/m≤sigmaSix p/3 := (div_le_iff₀ hmR).mpr (by nlinarith only [hd])
  have hdDist : sigmaSix p/3-(d:ℝ)/m≤1/m := by
    apply (le_div_iff₀ hmR).mpr
    have he : (sigmaSix p/3-(d:ℝ)/m)*(m:ℝ)=sigmaSix p*(m:ℝ)/3-d := by field_simp [hmR.ne'] <;> ring
    rw [he]
    linarith
  have haR : (a:ℝ)/m≤sigmaSix p := by
    dsimp [a]; push_cast
    calc (3*(d:ℝ))/m=3*((d:ℝ)/m) := by ring
         _ ≤ sigmaSix p := by linarith
  have haDist : sigmaSix p-(a:ℝ)/m≤3/m := by
    dsimp [a]; push_cast
    have he : sigmaSix p-(3*(d:ℝ))/m=3*(sigmaSix p/3-(d:ℝ)/m) := by ring
    rw [he]
    simp only [div_eq_mul_inv] at hdDist ⊢
    linarith only [hdDist]
  have hD := unit_cost_lipschitz (p:=p) (x:=sigmaSix p/3) (y:=(d:ℝ)/m)
    hp (by linarith) (by linarith) (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hdR)] at hD
  have hdMul := mul_le_mul_of_nonneg_left hdDist (show 0≤p by linarith)
  have hA := unit_cost_lipschitz (p:=p) (x:=sigmaSix p) (y:=(a:ℝ)/m)
    hp hσ0.le (by linarith) (by positivity) (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr haR)] at hA
  have haMul := mul_le_mul_of_nonneg_left haDist (show 0≤p by linarith)
  have hσeq := sigmaSix_balance hp
  refine ⟨a,ha,?_⟩
  unfold threeOuterScore
  apply le_min
  · dsimp [a]
    rw [threeBalanced_multiple,normalized_cost hm hdm]
    have h : F 1 p (sigmaSix p)-3*p/m≤3*F 1 p ((d:ℝ)/m) := by
      simp only [div_eq_mul_inv] at hD hdMul hσeq ⊢
      linarith only [hD,hdMul,hσeq]
    have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=p) hm).le
    linarith only [hh]
  · rw [normalized_cost hm ham]
    apply mul_le_mul_of_nonneg_left _ (partScale_pos (p:=p) hm).le
    simp only [div_eq_mul_inv] at hA haMul ⊢
    linarith only [hA,haMul]

lemma central_cap_uniform {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 2≤m) :
    threeCenterCap p m≤partScale p m*(2*F 1 p quarter+2*p/m) := by
  let q := m/4
  let z := (m/2+1)/2
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hq : q≤m := by omega
  have hz : z≤m := by omega
  have hq4 : (m:ℝ)-4≤4*(q:ℝ) := by
    have h : (m:ℝ)≤4*(q:ℝ)+4 := by exact_mod_cast (show m≤4*q+4 by omega)
    linarith
  have hq4' : 4*(q:ℝ)≤m := by exact_mod_cast (show 4*q≤m by omega)
  have hz4 : (m:ℝ)-4≤4*(z:ℝ) := by
    have h : (m:ℝ)≤4*(z:ℝ)+4 := by exact_mod_cast (show m≤4*z+4 by omega)
    linarith
  have hz4' : 4*(z:ℝ)≤(m:ℝ)+4 := by exact_mod_cast (show 4*z≤m+4 by omega)
  have hdist (x : ℕ) (hx : (m:ℝ)-4≤4*(x:ℝ)) (hx' : 4*(x:ℝ)≤(m:ℝ)+4) :
      |(x:ℝ)/m-quarter|≤1/m := by
    apply abs_le.mpr
    constructor
    · have h := (le_div_iff₀ hmR).mpr (show (quarter-1/m)*(m:ℝ)≤x by
        have he : (quarter-1/m)*(m:ℝ)=(m:ℝ)/4-1 := by unfold quarter; field_simp [hmR.ne'] <;> ring
        rw [he]; linarith)
      linarith
    · have h := (div_le_iff₀ hmR).mpr (show (x:ℝ)≤(quarter+1/m)*(m:ℝ) by
        have he : (quarter+1/m)*(m:ℝ)=(m:ℝ)/4+1 := by unfold quarter; field_simp [hmR.ne'] <;> ring
        rw [he]; linarith)
      linarith
  have hcost (x : ℕ) (hx : x≤m) (hxd : |(x:ℝ)/m-quarter|≤1/m) :
      F 1 p ((x:ℝ)/m)≤F 1 p quarter+p/m := by
    have h := unit_cost_lipschitz hp (x:=(x:ℝ)/m) (y:=quarter) (by positivity)
      ((div_le_iff₀ hmR).mpr (by simpa using (show (x:ℝ)≤m by exact_mod_cast hx))) quarter_pos.le (by norm_num [quarter])
    have hh := mul_le_mul_of_nonneg_left hxd (show 0≤p by linarith)
    simp only [div_eq_mul_inv] at h hh ⊢
    linarith only [h,hh]
  have hL := hcost q hq (hdist q hq4 (by linarith))
  have hR := hcost z hz (hdist z hz4 hz4')
  change F m p q+F m p z≤_
  rw [normalized_cost (by omega : 0<m) hq,normalized_cost (by omega : 0<m) hz]
  have h := mul_le_mul_of_nonneg_left (add_le_add hL hR) (partScale_pos (p:=p) (by omega : 0<m)).le
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

-- A non-asymptotic sufficient size theorem for all fixed real p≥6.
-- Both thresholds are finite: sigma<3/4 and the strict central gap.
theorem three_large_exact {p : ℝ} {m : ℕ} (hp : 6≤p) (hm : 8≤m)
    (hsize : 1≤(quarter-sigmaSix p/3)*(m:ℝ))
    (hgap : 5*p/m≤F 1 p (sigmaSix p)-2*F 1 p quarter) :
    ∃ j, m/2≤j ∧ j≤3*(m/4) ∧ threeBalanced p m j≤F m p j ∧
      (j<3*(m/4)→F m p (j+1:ℕ)≤threeBalanced p m (j+1)) ∧
      maximumValue p 3 m=some (threeCrossMaximum p m j) := by
  obtain ⟨a,ha,hW⟩ := outer_floor_witness hp (show 0<m by omega)
  have hcap := central_cap_uniform hp (show 2≤m by omega)
  have h := mul_le_mul_of_nonneg_left
    (show 2*F 1 p quarter+2*p/m≤F 1 p (sigmaSix p)-3*p/m by
      simp only [div_eq_mul_inv] at hgap ⊢
      linarith only [hgap])
    (partScale_pos (p:=p) (show 0<m by omega)).le
  exact three_exact_if_outer_witness hp (by omega) (by omega)
    (outer_endpoint_gate hp (by omega) hsize) ⟨a,ha,hcap.trans (h.trans hW)⟩

#print axioms unit_cost_lipschitz
#print axioms outer_floor_witness
#print axioms central_cap_uniform
#print axioms three_large_exact
end
end SparsePartition.RealPower
