import ProfileCubicTerminal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- Two-dimensional weak majorization under every convex increasing power. -/
lemma weak_pair_rpow {r X Y U V : ℝ} (hr : 1≤r) (hX : 0≤X)
    (hXU : X≤U) (hUV : U≤V) (hVY : V≤Y) (hSum : U+V≤X+Y) :
    U^r+V^r≤X^r+Y^r := by
  by_cases h : X=Y
  · have hu : U=X := by linarith
    have hv : V=X := by linarith
    rw [hu,hv,h]
  have hxy : X<Y := lt_of_le_of_ne (hXU.trans (hUV.trans hVY)) h
  let t := (U-X)/(Y-X)
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hXU) (sub_pos.mpr hxy).le
  have ht1 : t≤1 := (div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)
  have hte : t*(Y-X)=U-X := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hxy)]
  have hu : (1-t)*X+t*Y=U := by nlinarith only [hte]
  have hv : t*X+(1-t)*Y=X+Y-U := by nlinarith only [hte]
  have hY : 0≤Y := hX.trans hxy.le
  have hcv := convexOn_rpow hr
  have hc := hcv.2 (show X∈Ici (0:ℝ) from hX) (show Y∈Ici (0:ℝ) from hY)
    (by linarith : 0≤1-t) ht0 (by ring : (1-t)+t=1)
  have hd := hcv.2 (show X∈Ici (0:ℝ) from hX) (show Y∈Ici (0:ℝ) from hY)
    ht0 (by linarith : 0≤1-t) (by ring : t+(1-t)=1)
  simp only [smul_eq_mul] at hc hd
  rw [hu] at hc
  rw [hv] at hd
  have hv' := Real.rpow_le_rpow (hX.trans (hXU.trans hUV))
    (show V≤X+Y-U by linarith) (show 0≤r by linarith)
  linarith only [hc,hd,hv']

lemma F_power_from_cube {m x p : ℝ} (hx : 0≤x) (hxm : x≤m) :
    F m p x = (F m 3 x)^(p/3) := by
  have hg : 0≤g m x := mul_nonneg hx (sub_nonneg.mpr hxm)
  unfold F
  rw [←Real.rpow_mul hg]
  congr 1 <;> ring

lemma F_low_mono_nat {p : ℝ} {m x y : ℕ} (hp : 1≤p)
    (hxy : x≤y) (hy : 2*y≤m) : F m p x≤F m p y := by
  rcases eq_or_lt_of_le hxy with rfl|h
  · exact le_rfl
  · exact (low_strict (m:=(m:ℝ)) (x:=x) (y:=y) hp
      (by positivity) (by exact_mod_cast h) (by exact_mod_cast hy)).le

-- Actual integer rounded pair lower, lifted from the proved cubic bound.
lemma rounded_pair_real_lower_ordered {p : ℝ} {m b x y : ℕ} (hp : 3≤p)
    (hm : 0<m) (hb : 2*b≤m) (hs : x+y=b) (hxy : x≤y) :
    F m p (b/2:ℕ)+F m p ((b+1)/2:ℕ)≤F m p x+F m p y := by
  let d := b/2
  let z := (b+1)/2
  have hx : x≤d := by dsimp [d]; omega
  have hdz : d≤z := by dsimp [d,z]; omega
  have hzy : z≤y := by dsimp [z]; omega
  have hy : 2*y≤m := by omega
  have h1 := F_low_mono_nat (p:=3) (m:=m) (by norm_num) hx (by omega)
  have h2 := F_low_mono_nat (p:=3) (m:=m) (by norm_num) hdz (by omega)
  have h3 := F_low_mono_nat (p:=3) (m:=m) (by norm_num) hzy hy
  have h4 : F m 3 d+F m 3 z≤F m 3 x+F m 3 y := two_balanced_cube_lower hm hb hs
  have h0 : 0≤F m 3 x := Real.rpow_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show x≤m by omega)))) _
  have h := weak_pair_rpow (r:=p/3) (by linarith) h0 h1 h2 h3 h4
  change F m p d+F m p z≤F m p x+F m p y
  rw [F_power_from_cube (x:=(d:ℝ)) (by positivity) (by exact_mod_cast (show d≤m by omega)),
    F_power_from_cube (x:=(z:ℝ)) (by positivity) (by exact_mod_cast (show z≤m by omega)),
    F_power_from_cube (x:=(x:ℝ)) (by positivity) (by exact_mod_cast (show x≤m by omega)),
    F_power_from_cube (x:=(y:ℝ)) (by positivity) (by exact_mod_cast (show y≤m by omega))]
  exact h

lemma rounded_pair_real_lower {p : ℝ} {m b x y : ℕ} (hp : 3≤p)
    (hm : 0<m) (hb : 2*b≤m) (hs : x+y=b) :
    F m p (b/2:ℕ)+F m p ((b+1)/2:ℕ)≤F m p x+F m p y := by
  rcases le_total x y with h|h
  · exact rounded_pair_real_lower_ordered hp hm hb hs h
  · simpa only [add_comm (F m p y) (F m p x)] using
      rounded_pair_real_lower_ordered hp hm hb (by omega : y+x=b) h

lemma rounded_pair_real_trim {p : ℝ} {m b x y : ℕ} (hp : 3≤p)
    (hm : 0<m) (hb : 2*b≤m) (hs : b≤x+y) (hx : 2*x≤m) (hy : 2*y≤m) :
    F m p (b/2:ℕ)+F m p ((b+1)/2:ℕ)≤F m p x+F m p y := by
  let u := min b x
  let v := b-u
  have hu : u≤x := min_le_right _ _
  have hv : v≤y := by dsimp [u,v]; omega
  have h := rounded_pair_real_lower hp hm hb (show u+v=b by dsimp [u,v]; omega)
  exact h.trans (add_le_add (F_low_mono_nat (by linarith) hu hx) (F_low_mono_nat (by linarith) hv hy))

/-- Native exact center for all real p≥3, including odd part sizes. -/
theorem center_exact_three {p : ℝ} {m : ℕ} (hp : 3≤p) (hm : 2≤m) :
    minimumValue p 3 m (m+m/2)=some (threeCenterCap p m) := by
  let b := m/2
  have hb : 2*b≤m := by dsimp [b]; omega
  have hbpos : 0<b := by dsimp [b]; omega
  have hbm : b<m := by omega
  have h : ∀ c,candidate p 3 m (m+b) c→threeCenterCap p m≤c := by
    intro c hc
    have he : threeCenterCap p m=F m p (b/2:ℕ)+F m p ((b+1)/2:ℕ) := by
      unfold threeCenterCap b
      rw [show m/2/2=m/4 by omega]
    rw [he]
    rcases hc with hc|hc
    · obtain ⟨x,y,_,_,hs,hc⟩ := low_two_row_extract (by omega : 0<m) hbm hc
      rw [hc]
      exact rounded_pair_real_lower hp (by omega) hb hs
    · have hmass : 3*m-(m+b)=m+(m-b) := by omega
      rw [hmass] at hc
      obtain ⟨x,y,hx,hy,hs,hc⟩ := low_two_row_extract (by omega : 0<m) (show m-b<m by omega) hc
      rw [hc]
      exact rounded_pair_real_trim hp (by omega) hb (by omega) hx hy
  obtain ⟨c,hc,hc'⟩ := central_pair_candidate (p:=p) (m:=m) (a:=m+b)
    (by linarith) hm (by omega) (by omega)
  have hEq := le_antisymm hc' (h c hc)
  rw [hEq] at hc
  change minimumValue p 3 m (m+b)=some (threeCenterCap p m)
  simp only [minimumValue,if_pos (show m+b≤3*m by omega)]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hc,fun d hd=>h d (values_iff.mp hd)⟩

#print axioms center_exact_three
end
end SparsePartition.RealPower
