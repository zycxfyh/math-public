import ProfileCubicOuter

namespace SparsePartition.RealPower
noncomputable section

lemma cubic_center_lower_even {m : ℕ} (hm : 2≤m) (he : m%2=0) :
    partScale 3 m*(2*F 1 3 quarter)≤threeCenterCap 3 m := by
  let q:=m/4
  let z:=(m/2+1)/2
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hsum : (q:ℝ)+(z:ℝ)=(m:ℝ)/2 := by
    have H : (2:ℝ)*((q:ℝ)+(z:ℝ))=m := by exact_mod_cast (show 2*(q+z)=m by dsimp [q,z]; omega)
    linarith
  have hs : (q:ℝ)/m+(z:ℝ)/m=1/2 := by
    rw [←add_div,hsum]
    field_simp [hmR.ne'] <;> ring
  have ht : 0≤((q:ℝ)/m)*((z:ℝ)/m) := by positivity
  have ht' : ((q:ℝ)/m)*((z:ℝ)/m)≤1/16 := by
    calc _ ≤ (((q:ℝ)/m+(z:ℝ)/m)^2)/4 := by
          nlinarith only [sq_nonneg ((q:ℝ)/m-(z:ℝ)/m)]
         _ = _ := by rw [hs]; norm_num
  have h := cubic_pair_poly_anti (s:=1/2) (t:=((q:ℝ)/m)*((z:ℝ)/m)) (t':=1/16)
    (by norm_num) (by norm_num) ht ht' (by norm_num)
  have hpair := cubic_pair_identity ((q:ℝ)/m) ((z:ℝ)/m)
  rw [hs] at hpair
  rw [←hpair] at h
  have hC : cubicPairPoly (1/2) (1/16)=2*F 1 3 quarter := by
    norm_num [cubicPairPoly,quarter,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [hC] at h
  change partScale 3 m*(2*F 1 3 quarter)≤F m 3 q+F m 3 z
  rw [normalized_cost (by omega : 0<m) (show q≤m by dsimp [q]; omega),
    normalized_cost (by omega : 0<m) (show z≤m by dsimp [z]; omega)]
  have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=3) (by omega : 0<m)).le
  linarith only [hh]

-- Local lower tangent at the quarter, established by a direct rational
-- polynomial identity (not a convexity assumption on the whole interval).
lemma cubic_quarter_tangent_lower {u : ℝ} (hu : -(1/16:ℝ)≤u) (hu' : u≤1/16) :
    F 1 3 quarter+(27/512)*u≤F 1 3 (quarter+u) := by
  have h2 : u^2≤1/256 := by
    nlinarith only [mul_nonneg (show 0≤(1/16:ℝ)-u by linarith) (show 0≤u+1/16 by linarith)]
  have h3 : -(1/4096:ℝ)≤u^3 := by
    have h := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    nlinarith only [h,h2]
  have h4 : u^4≤1/65536 := by
    have h := pow_le_pow_left₀ (sq_nonneg u) h2 2
    nlinarith only [h]
  have hBracket : 0≤9/256-(7/16)*u-(3/16)*u^2+(3/2)*u^3-u^4 := by
    linarith only [hu',h2,h3,h4]
  have hh := mul_nonneg (sq_nonneg u) hBracket
  simp only [F,g,quarter,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  nlinarith only [hh]

lemma quarter_grid_dist {m x : ℕ} (hm : 0<m)
    (hx : (m:ℝ)-4≤4*(x:ℝ)) (hx' : 4*(x:ℝ)≤(m:ℝ)+4) :
    |(x:ℝ)/m-quarter|≤1/m := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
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

lemma cubic_center_lower_general {m : ℕ} (hm : 16≤m) :
    partScale 3 m*(2*F 1 3 quarter-27/(1024*(m:ℝ)))≤threeCenterCap 3 m := by
  let q:=m/4
  let z:=(m/2+1)/2
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hm16 : (16:ℝ)≤m := by exact_mod_cast hm
  have hunit : 1/(m:ℝ)≤1/16 := one_div_le_one_div_of_le (by norm_num) hm16
  have hq : (m:ℝ)-4≤4*(q:ℝ) := by
    have h : (m:ℝ)≤4*(q:ℝ)+4 := by exact_mod_cast (show m≤4*q+4 by dsimp [q]; omega)
    linarith
  have hq' : 4*(q:ℝ)≤(m:ℝ)+4 := by exact_mod_cast (show 4*q≤m+4 by dsimp [q]; omega)
  have hz : (m:ℝ)-4≤4*(z:ℝ) := by
    have h : (m:ℝ)≤4*(z:ℝ)+4 := by exact_mod_cast (show m≤4*z+4 by dsimp [z]; omega)
    linarith
  have hz' : 4*(z:ℝ)≤(m:ℝ)+4 := by exact_mod_cast (show 4*z≤m+4 by dsimp [z]; omega)
  have hqd := abs_le.mp ((quarter_grid_dist (by omega) hq hq').trans hunit)
  have hzd := abs_le.mp ((quarter_grid_dist (by omega) hz hz').trans hunit)
  have h1 := cubic_quarter_tangent_lower hqd.1 hqd.2
  have h2 := cubic_quarter_tangent_lower hzd.1 hzd.2
  have hEq (x : ℝ) : quarter+(x-quarter)=x := by ring
  rw [hEq] at h1 h2
  have hsum : (m:ℝ)≤2*((q:ℝ)+(z:ℝ))+1 := by
    exact_mod_cast (show m≤2*(q+z)+1 by dsimp [q,z]; omega)
  have hsum' : (1/2:ℝ)-1/(2*m)≤(q:ℝ)/m+(z:ℝ)/m := by
    rw [←add_div]
    apply (le_div_iff₀ hmR).mpr
    field_simp [hmR.ne'] <;> linarith
  have h : 2*F 1 3 quarter-27/(1024*(m:ℝ))≤F 1 3 ((q:ℝ)/m)+F 1 3 ((z:ℝ)/m) := by
    unfold quarter at h1 h2 ⊢
    simp only [div_eq_mul_inv,mul_inv_rev] at h1 h2 hsum' ⊢
    norm_num at h1 h2 hsum' ⊢
    linarith only [h1,h2,hsum']
  change partScale 3 m*(2*F 1 3 quarter-27/(1024*(m:ℝ)))≤F m 3 q+F m 3 z
  rw [normalized_cost (by omega : 0<m) (show q≤m by dsimp [q]; omega),
    normalized_cost (by omega : 0<m) (show z≤m by dsimp [z]; omega)]
  have hh := mul_le_mul_of_nonneg_left h (partScale_pos (p:=3) (by omega : 0<m)).le
  linarith only [hh]

-- Bound actual min by outer feasible scores, with a rational dividing shore.
lemma cubic_outer_split_bound {m : ℕ} {r C : ℝ} (hm : 2≤m) (hr : 1/2≤r) (hr' : r≤1)
    (hA : partScale 3 m*(3*F 1 3 (r/3)+1/(10*(m:ℝ)^2))≤C)
    (hS : partScale 3 m*F 1 3 r≤C) :
    ∀ a<m,cubicOuterScore m a≤C := by
  intro a ha
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have haR : (a:ℝ)≤m := by exact_mod_cast ha.le
  unfold cubicOuterScore
  by_cases h : (a:ℝ)/m≤r
  · have hh := cubic_rounded_three_upper hm ha.le
    have hx : (a:ℝ)/(3*m)≤r/3 := by
      have he : (a:ℝ)/(3*m)=((a:ℝ)/m)/3 := by ring
      rw [he]; linarith
    have hf : F 1 3 ((a:ℝ)/(3*m))≤F 1 3 (r/3) := by
      rcases eq_or_lt_of_le hx with hEq|hlt
      · rw [hEq]
      · exact (low_strict (m:=1) (by norm_num : (1:ℝ)≤3) (by positivity) hlt (by linarith)).le
    have hmul := mul_le_mul_of_nonneg_left
      (show 3*F 1 3 ((a:ℝ)/(3*m))+1/(10*(m:ℝ)^2)≤3*F 1 3 (r/3)+1/(10*(m:ℝ)^2) by linarith)
      (partScale_pos (p:=3) (by omega : 0<m)).le
    exact (min_le_left _ _).trans (hh.trans (hmul.trans hA))
  · have hs : (a:ℝ)/m≤1 := (div_le_iff₀ hmR).mpr (by simpa using haR)
    have hg : g 1 ((a:ℝ)/m)≤g 1 r := by
      have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤(a:ℝ)/m-r by linarith)
        (show 1-(a:ℝ)/m-r≤0 by linarith)
      unfold g
      nlinarith only [hh]
    have hf : F 1 3 ((a:ℝ)/m)≤F 1 3 r := Real.rpow_le_rpow (g_nonneg_norm (by positivity) hs) hg (by norm_num)
    rw [normalized_cost (by omega : 0<m) ha.le]
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hf (partScale_pos (p:=3) (by omega : 0<m)).le).trans hS)

lemma rounding_error_mono {m n : ℕ} (hn : 0<n) (h : n≤m) :
    1/(10*(m:ℝ)^2)≤1/(10*(n:ℝ)^2) := by
  apply one_div_le_one_div_of_le (by positivity)
  have hnR : (n:ℝ)≤m := by exact_mod_cast h
  have hp := pow_le_pow_left₀ (show (0:ℝ)≤n by positivity) hnR 2
  linarith

theorem cubic_even_large {m : ℕ} (hm : 44≤m) (he : m%2=0) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  have hc := cubic_center_lower_even (by omega : 2≤m) he
  have hE := rounding_error_mono (n:=44) (by decide) hm
  have hA : 3*F 1 3 ((309/500:ℝ)/3)+1/(10*(44:ℝ)^2)≤2*F 1 3 quarter := by
    norm_num [F,g,quarter,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have hS : F 1 3 (309/500:ℝ)≤2*F 1 3 quarter := by
    norm_num [F,g,quarter,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  apply cubic_global_from_outer (by omega)
  apply cubic_outer_split_bound (r:=309/500) (by omega) (by norm_num) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left (show 3*F 1 3 ((309/500:ℝ)/3)+1/(10*(m:ℝ)^2)≤2*F 1 3 quarter by
        linarith only [hA,hE]) (partScale_pos (p:=3) (by omega : 0<m)).le).trans hc
  · exact (mul_le_mul_of_nonneg_left hS (partScale_pos (p:=3) (by omega : 0<m)).le).trans hc

theorem cubic_all_large {m : ℕ} (hm : 667≤m) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  have hc := cubic_center_lower_general (by omega : 16≤m)
  have hE := rounding_error_mono (n:=667) (by decide) hm
  have hmR : (667:ℝ)≤m := by exact_mod_cast hm
  have hD : 27/(1024*(m:ℝ))≤27/(1024*(667:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity : 0<1024*(m:ℝ)) (by norm_num : 0<1024*(667:ℝ))).mpr
    linarith
  have hA : 3*F 1 3 ((30917/50000:ℝ)/3)+1/(10*(667:ℝ)^2)≤
       2*F 1 3 quarter-27/(1024*(667:ℝ)) := by
    norm_num [F,g,quarter,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have hS : F 1 3 (30917/50000:ℝ)≤2*F 1 3 quarter-27/(1024*(667:ℝ)) := by
    norm_num [F,g,quarter,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  apply cubic_global_from_outer (by omega)
  apply cubic_outer_split_bound (r:=30917/50000) (by omega) (by norm_num) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left (show 3*F 1 3 ((30917/50000:ℝ)/3)+1/(10*(m:ℝ)^2)≤
        2*F 1 3 quarter-27/(1024*(m:ℝ)) by linarith only [hA,hE,hD]) (partScale_pos (p:=3) (by omega : 0<m)).le).trans hc
  · exact (mul_le_mul_of_nonneg_left (show F 1 3 (30917/50000:ℝ)≤
        2*F 1 3 quarter-27/(1024*(m:ℝ)) by linarith only [hS,hD]) (partScale_pos (p:=3) (by omega : 0<m)).le).trans hc

#print axioms cubic_center_lower_even
#print axioms cubic_center_lower_general
#print axioms cubic_even_large
#print axioms cubic_all_large
end
end SparsePartition.RealPower
