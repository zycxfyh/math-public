import ProfileK3AsymptoticSix

namespace SparsePartition.RealPower
noncomputable section

def cubicPairPoly (s t : ℝ) : ℝ :=
  (s*(1-s))^3 + 3*s*(1-s)^2*(2*s-1)*t +
    3*(1-s)*(3*s-2)*t^2 + 2*t^3

lemma cubic_pair_identity (x y : ℝ) :
    F 1 3 x+F 1 3 y=cubicPairPoly (x+y) (x*y) := by
  simp only [cubicPairPoly,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] <;> ring

-- Fixed residual mass at most half: increasing the product of the two
-- nonnegative quotas never increases the cubic objective.
lemma cubic_pair_poly_anti {s t t' : ℝ} (hs : 0≤s) (hs' : s≤1/2)
    (ht : 0≤t) (htt : t≤t') (ht' : t'≤s^2/4) :
    cubicPairPoly s t'≤cubicPairPoly s t := by
  let L := 3*s*(1-s)^2*(2*s-1)
  let Q := 3*(1-s)*(3*s-2)
  have hL : L≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hq1 := mul_le_mul_of_nonpos_right (show (1/2:ℝ)≤1-s by linarith)
    (show 3*s-2≤0 by linarith)
  have hq2 := mul_le_mul_of_nonneg_left (show 3*s-2≤-(1/2:ℝ) by linarith)
    (show (0:ℝ)≤1/2 by norm_num)
  have hQ : Q≤-(3/4:ℝ) := by dsimp [Q]; linarith only [hq1,hq2]
  have hsq := mul_le_mul_of_nonneg_left hs' hs
  have hcap : t'≤1/16 := by nlinarith only [hs',hsq,ht']
  have ht0 : 0≤t' := ht.trans htt
  have htcap := htt.trans hcap
  have h1 := mul_le_mul_of_nonneg_left hcap ht0
  have h2 := mul_le_mul_of_nonneg_left hcap ht
  have h3 := mul_le_mul_of_nonneg_left htcap ht
  have h4 := mul_le_mul_of_nonneg_right hQ (show 0≤t+t' by linarith)
  have hbr : L+Q*(t+t')+2*(t'^2+t'*t+t^2)≤0 := by nlinarith only [hL,h1,h2,h3,h4,ht,ht0]
  have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htt) hbr
  dsimp [L,Q] at h5
  unfold cubicPairPoly
  nlinarith only [h5]

-- On an integer grid, floor/ceil equalization maximizes the product.
lemma rounded_pair_product {b x y : ℕ} (h : x+y=b) :
    (x:ℝ)*(y:ℝ)≤((b/2:ℕ):ℝ)*(((b+1)/2:ℕ):ℝ) := by
  let d := b/2
  let z := (b+1)/2
  have hsum : (x:ℝ)+(y:ℝ)=(d:ℝ)+(z:ℝ) := by
    exact_mod_cast (show x+y=d+z by dsimp [d,z]; omega)
  change (x:ℝ)*(y:ℝ)≤(d:ℝ)*(z:ℝ)
  by_cases hx : x≤d
  · have hx' : (x:ℝ)≤d := by exact_mod_cast hx
    have hz : (x:ℝ)≤z := by exact_mod_cast (show x≤z by dsimp [d,z] at *; omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hz),
      congrArg (fun v:ℝ=>v*(x:ℝ)) hsum]
  · have hy : y≤d := by dsimp [d] at *; omega
    have hy' : (y:ℝ)≤d := by exact_mod_cast hy
    have hz : (y:ℝ)≤z := by exact_mod_cast (show y≤z by dsimp [d,z] at *; omega)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz),
      congrArg (fun v:ℝ=>v*(y:ℝ)) hsum]

def twoBalancedCube (m b : ℕ) : ℝ :=
  F m 3 (b/2:ℕ)+F m 3 ((b+1)/2:ℕ)

theorem two_balanced_cube_lower {m b x y : ℕ} (hm : 0<m)
    (hb : 2*b≤m) (hxy : x+y=b) :
    twoBalancedCube m b≤F m 3 x+F m 3 y := by
  let d := b/2
  let z := (b+1)/2
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hs : 0≤(b:ℝ)/m := by positivity
  have hs' : (b:ℝ)/m≤1/2 := (div_le_iff₀ hmR).mpr (by
    have h : 2*(b:ℝ)≤m := by exact_mod_cast hb
    linarith)
  have hsum : (x:ℝ)/m+(y:ℝ)/m=(b:ℝ)/m := by
    rw [←add_div,←Nat.cast_add,hxy]
  have hsum' : (d:ℝ)/m+(z:ℝ)/m=(b:ℝ)/m := by
    rw [←add_div,←Nat.cast_add,show d+z=b by dsimp [d,z]; omega]
  have hprod : ((x:ℝ)/m)*((y:ℝ)/m)≤((d:ℝ)/m)*((z:ℝ)/m) := by
    rw [div_mul_div_comm,div_mul_div_comm]
    exact (div_le_div_iff_of_pos_right (mul_pos hmR hmR)).mpr (rounded_pair_product hxy)
  have hprod' : ((d:ℝ)/m)*((z:ℝ)/m)≤((b:ℝ)/m)^2/4 := by
    rw [←hsum']
    nlinarith only [sq_nonneg ((d:ℝ)/m-(z:ℝ)/m)]
  have h := cubic_pair_poly_anti hs hs' (show 0≤((x:ℝ)/m)*((y:ℝ)/m) by positivity) hprod hprod'
  have hX := cubic_pair_identity ((x:ℝ)/m) ((y:ℝ)/m)
  have hD := cubic_pair_identity ((d:ℝ)/m) ((z:ℝ)/m)
  rw [hsum] at hX
  rw [hsum'] at hD
  rw [←hX,←hD] at h
  change F m 3 d+F m 3 z≤F m 3 x+F m 3 y
  rw [normalized_cost hm (show d≤m by dsimp [d]; omega),
    normalized_cost hm (show z≤m by dsimp [z]; omega),
    normalized_cost hm (show x≤m by omega),normalized_cost hm (show y≤m by omega)]
  have he := mul_le_mul_of_nonneg_left h (partScale_pos (p:=3) hm).le
  linarith only [he]

-- Trimming a larger low residual down to a mass at most half preserves
-- the lower bound. This is needed for the actual complementary profile.
lemma two_low_trim_lower {m b x y : ℕ} (hm : 0<m) (hb : 2*b≤m)
    (hxy : b≤x+y) (hx : 2*x≤m) (hy : 2*y≤m) :
    twoBalancedCube m b≤F m 3 x+F m 3 y := by
  let u := min b x
  let v := b-u
  have hu : u≤x := min_le_right _ _
  have hv : v≤y := by dsimp [u,v]; omega
  have huv : u+v=b := by dsimp [u,v]; omega
  have h0 := two_balanced_cube_lower hm hb huv
  have hmono (r t : ℕ) (hrt : r≤t) (ht : 2*t≤m) : F m 3 r≤F m 3 t := by
    rcases eq_or_lt_of_le hrt with rfl|hr
    · exact le_rfl
    · exact (low_strict (m:=(m:ℝ)) (x:=r) (y:=t) (by norm_num : (1:ℝ)≤3) (by positivity) (by exact_mod_cast hr) (by exact_mod_cast ht)).le
  exact h0.trans (add_le_add (hmono u x hu hx) (hmono v y hv hy))

#print axioms cubic_pair_poly_anti
#print axioms two_balanced_cube_lower
#print axioms two_low_trim_lower

end
end SparsePartition.RealPower
