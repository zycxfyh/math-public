import ProfileK3CrossSix

namespace SparsePartition.RealPower
noncomputable section

def alphaSix (p : ℝ) : ℝ := (3:ℝ)^(1/p)
def sigmaSix (p : ℝ) : ℝ := (9-3*alphaSix p)/(9-alphaSix p)
def outerRatio (a : ℝ) : ℝ := 32*a*(3-a)/(9-a)^2

lemma alphaSix_pow {p : ℝ} (hp : 6≤p) : alphaSix p ^ p = 3 := by
  unfold alphaSix
  rw [←Real.rpow_mul (by norm_num : 0≤(3:ℝ))]
  have h : 1/p*p=1 := by field_simp [show p≠0 by linarith]
  rw [h,Real.rpow_one]

lemma alphaSix_bounds {p : ℝ} (hp : 6≤p) : 1<alphaSix p ∧ alphaSix p≤5/4 := by
  have ha0 : 0≤alphaSix p := Real.rpow_nonneg (by norm_num) _
  have hpos : 0<p := by linarith
  have hap := alphaSix_pow hp
  constructor
  · apply (Real.rpow_lt_rpow_iff (by norm_num : 0≤(1:ℝ)) ha0 hpos).mp
    rw [Real.one_rpow,hap]
    norm_num
  · apply (Real.rpow_le_rpow_iff ha0 (by norm_num : 0≤(5/4:ℝ)) hpos).mp
    rw [hap]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(5/4:ℝ)) hp
    have h6 : (5/4:ℝ)^(6:ℝ) = (15625/4096:ℝ) := by
      rw [show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]
      norm_num
    rw [h6] at h
    linarith

lemma sigmaSix_bounds {p : ℝ} (hp : 6≤p) : half<sigmaSix p ∧ sigmaSix p<3/4 := by
  obtain ⟨hα,hα'⟩ := alphaSix_bounds hp
  have hd : 0<9-alphaSix p := by linarith
  unfold sigmaSix
  constructor
  · apply (lt_div_iff₀ hd).mpr
    norm_num [half]
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith

lemma sigmaSix_balance_g {p : ℝ} (hp : 6≤p) :
    g 1 (sigmaSix p) = alphaSix p*g 1 (sigmaSix p/3) := by
  have hd : 9-alphaSix p≠0 := by have := (alphaSix_bounds hp).2; linarith
  unfold sigmaSix g
  field_simp [hd] <;> ring

lemma sigmaSix_balance {p : ℝ} (hp : 6≤p) :
    F 1 p (sigmaSix p)=3*F 1 p (sigmaSix p/3) := by
  obtain ⟨hs,hs'⟩ := sigmaSix_bounds hp
  obtain ⟨ha,_⟩ := alphaSix_bounds hp
  unfold F
  rw [sigmaSix_balance_g hp,Real.mul_rpow (by linarith : 0≤alphaSix p)
    (g_nonneg_norm (by linarith [show half=(1:ℝ)/2 from rfl])
      (by linarith)),alphaSix_pow hp]

-- Exact polynomial lower for the central-versus-outer gap. The expression
-- factors into a positive linear factor and a visibly positive bracket.
lemma ratio_cube_ge {a : ℝ} (ha : 1≤a) (ha' : a≤5/4) :
    a^2 ≤ outerRatio a ^ 3 := by
  let t := a-1
  have ht : 0≤t := by dsimp [t]; linarith
  have ht' : t≤1/4 := by dsimp [t]; linarith
  have ht3 : t^3≤1/64 := by
    calc
      t^3≤(1/4:ℝ)^3 := pow_le_pow_left₀ ht ht' _
      _ = _ := by norm_num
  have ht5 : t^5≤1/1024 := by
    calc
      t^5≤(1/4:ℝ)^5 := pow_le_pow_left₀ ht ht' _
      _ = _ := by norm_num
  have hB : 0≤65536-258048*t+174080*t^2-33728*t^3+48*t^4-t^5 := by
    nlinarith only [ht',ht3,ht5,sq_nonneg t,pow_nonneg ht 4]
  have hP := mul_nonneg ht hB
  have hpoly : 0≤32^3*a*(3-a)^3-(9-a)^6 := by
    dsimp [t] at hP
    nlinarith only [hP]
  have hd : 0<(9-a)^6 := pow_pos (by linarith) _
  have hr : outerRatio a ^ 3=(32*a*(3-a))^3/(9-a)^6 := by
    unfold outerRatio
    rw [div_pow]
    congr 1 <;> ring
  rw [hr]
  apply (le_div_iff₀ hd).mpr
  have hmul := mul_nonneg (sq_nonneg a) hpoly
  nlinarith only [hmul]

lemma ratio_nonneg {a : ℝ} (ha : 1≤a) (ha' : a≤5/4) : 0≤outerRatio a :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg _)

lemma sigmaSix_ratio {p : ℝ} (hp : 6≤p) :
    g 1 (sigmaSix p)=outerRatio (alphaSix p)*g 1 quarter := by
  have hd : 9-alphaSix p≠0 := by have := (alphaSix_bounds hp).2; linarith
  rw [g_quarter]
  unfold sigmaSix outerRatio g
  field_simp [hd] <;> ring

theorem sigmaSix_strict_gap {p : ℝ} (hp : 6≤p) :
    2*F 1 p quarter < F 1 p (sigmaSix p) := by
  let a := alphaSix p
  let R := outerRatio a
  obtain ⟨ha,ha'⟩ := alphaSix_bounds hp
  have ha0 : 0≤a := by dsimp [a]; linarith
  have hR0 : 0≤R := ratio_nonneg ha.le ha'
  have hpow := Real.rpow_le_rpow (sq_nonneg a) (ratio_cube_ge ha.le ha') (show 0≤p by linarith)
  have hleft : (a^2)^p=9 := by
    calc
      (a^2)^p = (a^(2:ℝ))^p := by rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
      _ = a^((2:ℝ)*p) := (Real.rpow_mul ha0 _ _).symm
      _ = a^(p*(2:ℝ)) := by rw [mul_comm]
      _ = (a^p)^(2:ℝ) := Real.rpow_mul ha0 _ _
      _ = 9 := by rw [show a^p=3 from alphaSix_pow hp,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]; norm_num
  have hright : (R^3)^p=(R^p)^3 := by
    calc
      (R^3)^p=(R^(3:ℝ))^p := by rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      _ = R^((3:ℝ)*p) := (Real.rpow_mul hR0 _ _).symm
      _ = R^(p*(3:ℝ)) := by rw [mul_comm]
      _ = (R^p)^(3:ℝ) := Real.rpow_mul hR0 _ _
      _ = _ := by rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  change (a^2)^p≤(R^3)^p at hpow
  rw [hleft,hright] at hpow
  have hR : 2<R^p := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hR0 _) hn 3
    norm_num at hh
    linarith
  have hFq : 0<F 1 p quarter := by unfold F; rw [g_quarter]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hEq : F 1 p (sigmaSix p)=R^p*F 1 p quarter := by
    unfold F
    rw [sigmaSix_ratio hp,Real.mul_rpow hR0 (by rw [g_quarter]; norm_num)]
  rw [hEq]
  exact mul_lt_mul_of_pos_right hR hFq

#print axioms alphaSix_bounds
#print axioms sigmaSix_balance
#print axioms sigmaSix_strict_gap
end
end SparsePartition.RealPower
