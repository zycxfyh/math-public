import ProfileLowPowerGlobal

namespace SparsePartition.RealPower
noncomputable section

def lowPowerP0 : ℝ := 99/50

/-- Exact rational-power bound used for the normalized rounded triple. -/
lemma lowPower_gate_upper_scalar :
    3*(4/7:ℝ)^lowPowerP0 < 999/1000 := by
  apply (Real.rpow_lt_rpow_iff (by positivity : 0≤3*(4/7:ℝ)^lowPowerP0)
    (by norm_num : 0≤(999/1000:ℝ)) (by norm_num : 0<(50:ℝ))).mp
  rw [Real.mul_rpow (by norm_num : 0≤(3:ℝ)) (Real.rpow_nonneg (by norm_num : 0≤(4/7:ℝ)) _),
    ←Real.rpow_mul (by norm_num : 0≤(4/7:ℝ))]
  have he : lowPowerP0*50=(99:ℝ) := by norm_num [lowPowerP0]
  rw [he]
  norm_num [show (50:ℝ)=((50:ℕ):ℝ) by norm_num,
    show (99:ℝ)=((99:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- The normalized transfer pair costs at least the pure score below the rational gate.
    Uses only Bernoulli and an exact integer root bound, not numerical logs. -/
lemma lowPower_gate_lower_scalar {h p : ℝ} (hh:69≤h)
    (hp:1≤p) (hp0:p≤lowPowerP0) :
    1≤(2/(h+1))^p+(1-2/(h*(h+1)))^p := by
  let L := h*(h+1)
  let u := 2/(h+1)
  let v := 1-2/L
  have hh0 : 0<h := by linarith
  have hh1 : 0<h+1 := by linarith
  have hL : 0<L := mul_pos hh0 hh1
  have hL2 : 2≤L := by
    dsimp [L]
    nlinarith only [hh,mul_nonneg (show 0≤h by linarith) (show 0≤h-69 by linarith)]
  have hu0 : 0<u := div_pos (by norm_num) hh1
  have hu1 : u≤1 := (div_le_iff₀ hh1).mpr (by linarith)
  have hv0 : 0≤v := sub_nonneg.mpr ((div_le_iff₀ hL).mpr (by simpa using hL2))
  have hv1 : v≤1 := by dsimp [v]; linarith [div_nonneg (by norm_num : (0:ℝ)≤2) hL.le]
  have hroot : u^(1/50:ℝ)≤99/100 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hu0.le _)
      (by norm_num : 0≤(99/100:ℝ)) (by norm_num : 0<(50:ℝ))).mp
    rw [←Real.rpow_mul hu0.le]
    norm_num [show (50:ℝ)=((50:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact ((div_le_iff₀ hh1).mpr (by linarith : (2:ℝ)≤(1/35)*(h+1))).trans (by norm_num)
  have hprod : u^lowPowerP0*u^(1/50:ℝ)=u^2 := by
    rw [←Real.rpow_add hu0,show lowPowerP0+(1/50:ℝ)=2 by norm_num [lowPowerP0],Real.rpow_two]
  have hn : 0≤(2*lowPowerP0)/L := div_nonneg (by norm_num [lowPowerP0]) hL.le
  have hquad : (2*lowPowerP0/L)*(99/100:ℝ)≤u^2 := by
    dsimp [L,u]
    rw [div_mul_eq_mul_div₀,div_pow]
    apply (div_le_div_iff₀ (mul_pos hh0 hh1) (sq_pos_of_pos hh1)).2
    have hlin : (2*lowPowerP0*(99/100:ℝ))*(h+1)≤4*h := by
      norm_num [lowPowerP0]
      linarith
    have hm := mul_le_mul_of_nonneg_right hlin hh1.le
    nlinarith only [hm]
  have hpos : 0<u^(1/50:ℝ) := Real.rpow_pos_of_pos hu0 _
  have huP : 2*lowPowerP0/L≤u^lowPowerP0 := by
    apply (le_of_mul_le_mul_right ?_ hpos)
    calc
      (2*lowPowerP0/L)*u^(1/50:ℝ)≤(2*lowPowerP0/L)*(99/100:ℝ) :=
        mul_le_mul_of_nonneg_left hroot hn
      _≤u^2 := hquad
      _=u^lowPowerP0*u^(1/50:ℝ) := hprod.symm
  have hber := one_add_mul_self_le_rpow_one_add (s:=-(2/L))
    (show -1≤-(2/L) by dsimp [v] at hv0; linarith)
    (p:=lowPowerP0) (by norm_num [lowPowerP0])
  have hber' : 1-2*lowPowerP0/L≤v^lowPowerP0 := by
    convert hber using 1 <;> (try dsimp [v]) <;> ring
  have hmonU := Real.rpow_le_rpow_of_exponent_ge' hu0.le hu1 (show 0≤p by linarith) hp0
  have hmonV := Real.rpow_le_rpow_of_exponent_ge' hv0 hv1 (show 0≤p by linarith) hp0
  change 1≤u^p+v^p
  linarith only [huP,hber',hmonU,hmonV]

lemma lowPower_gate_center_floor {h p : ℝ} (hh:69≤h) (hp:1≤p) (hp2:p≤2) :
    (999/1000:ℝ)<(1-2/(h*(h+1)))^p := by
  let L := h*(h+1)
  have hL : 4000<L := by
    dsimp [L]
    nlinarith only [hh,mul_nonneg (show 0≤h-69 by linarith) (show 0≤h by linarith)]
  have hL0 : 0<L := by linarith
  have hv : 0≤1-2/L := sub_nonneg.mpr ((div_le_iff₀ hL0).mpr (by linarith))
  have hv1 : 1-2/L≤1 := sub_le_self _ (div_nonneg (by norm_num) hL0.le)
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hv hv1 (show 0≤p by linarith) hp2
  rw [Real.rpow_two] at hpow
  have h4 : 4/L < (1/1000:ℝ) := (div_lt_iff₀ hL0).mpr (by linarith)
  change (999/1000:ℝ)<(1-2/L)^p
  have hs : 1-4/L≤(1-2/L)^2 := by
    calc
      _≤(1-4/L)+(2/L)^2 := le_add_of_nonneg_right (sq_nonneg _)
      _=(1-2/L)^2 := by ring
  linarith only [h4,hpow,hs]

#print axioms lowPower_gate_upper_scalar
#print axioms lowPower_gate_lower_scalar
#print axioms lowPower_gate_center_floor
end
end SparsePartition.RealPower
