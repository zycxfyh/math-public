import ProfileSaturationPhase
import Mathlib.Data.Nat.Sqrt

namespace SparsePartition.RealPower
noncomputable section

lemma near_end_ratio {m q : ℕ} {p : ℝ} (hm : 2≤m) (hq : 0<q)
    (hqm : 2*q≤m) (hsq : 2*m≤q*q) (hp : 2≤p) :
    ((m-q:ℕ):ℝ)*unitRate m p≤F m p (m-q:ℕ) := by
  let b:=m-q
  have hbq : b+q=m := by dsimp [b]; omega
  have hb1 : 1≤b := by omega
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hbR : (1:ℝ)≤b := by exact_mod_cast hb1
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hsum : (b:ℝ)+q=m := by exact_mod_cast hbq
  have hhalf : (m:ℝ)≤2*b := by exact_mod_cast (show m≤2*b by omega)
  have hsqR : 2*(m:ℝ)≤(q:ℝ)*(q:ℝ) := by exact_mod_cast hsq
  have hgb : g m b=(b:ℝ)*q := by unfold g; congr 1; linarith
  have hg1 : g m 1=(m:ℝ)-1 := by unfold g; ring
  have hg1pos : 0<g m 1 := by rw [hg1]; linarith
  have hgg : g m 1≤g m b := by
    rw [hg1,hgb]
    have h := mul_nonneg (show 0≤(b:ℝ)-1 by linarith) (show 0≤(q:ℝ)-1 by linarith)
    nlinarith only [h,hsum]
  let r:=g m b/g m 1
  have hr : 1≤r := (le_div_iff₀ hg1pos).mpr (by simpa using hgg)
  have hmprod : ((m:ℝ)-1)^2≤(b:ℝ)*((q:ℝ)^2) := by
    have h1 := mul_le_mul_of_nonneg_left hsqR (show 0≤(b:ℝ) by linarith)
    have h2 := mul_le_mul_of_nonneg_right hhalf (show 0≤(m:ℝ) by linarith)
    nlinarith only [h1,h2,hmR]
  have hr_sq : (b:ℝ)≤r^2 := by
    unfold r
    rw [div_pow,le_div_iff₀ (pow_pos hg1pos 2),hg1,hgb]
    have h := mul_le_mul_of_nonneg_left hmprod (show 0≤(b:ℝ) by linarith)
    nlinarith only [h]
  have hrp : (b:ℝ)≤r^p := hr_sq.trans (by simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hr hp)
  have hF : F m p b=r^p*unitRate m p := by
    unfold r unitRate F
    rw [Real.div_rpow (hg1pos.le.trans hgg) hg1pos.le]
    have hn : g m 1 ^ p≠0 := (Real.rpow_pos_of_pos hg1pos p).ne'
    field_simp
  change (b:ℝ)*unitRate m p≤F m p b
  rw [hF]
  exact mul_le_mul_of_nonneg_right hrp (unit_nonneg m p hm)

theorem saturated_quantitative {k m q : ℕ} {p : ℝ} (hk : 1≤k) (hm : 2≤m)
    (hcap : m≤k+2) (hp : 2≤p) (hq : 0<q) (hqm : 2*q≤m) (hsq : 2*m≤q*q) :
    ∃ C, maximumValue p k m=some C ∧
      ((m-q:ℕ):ℝ)*unitRate m p≤C ∧ C≤((m-1:ℕ):ℝ)*unitRate m p := by
  obtain ⟨C,hC,_,_⟩ := original_bipartite_maximum (k:=k) (m:=m) (p:=p) (by omega) (by linarith : 1≤p)
  have hs := saturated_maximum hk hm hcap (by linarith : 1≤p)
  rw [hC] at hs
  have hsmax : saturatedMaximum p m=some C := hs.symm
  have hmax := List.max?_eq_some_iff.mp hsmax
  have hbm : m-q<m := by omega
  have hF := near_end_ratio hm hq hqm hsq hp
  have hl := hmax.2 _ (sat_mem (p:=p) hbm)
  rw [saturatedScore,min_eq_left hF] at hl
  obtain ⟨b,hb,hbC⟩ := List.mem_map.mp hmax.1
  have hb' := List.mem_range.mp hb
  have hu : C≤(b:ℝ)*unitRate m p := hbC ▸ min_le_left _ _
  refine ⟨C,hC,hl,hu.trans (mul_le_mul_of_nonneg_right ?_ (unit_nonneg m p hm))⟩
  exact_mod_cast (show b≤m-1 by omega)

def errorQuota (m:ℕ) : ℕ := 2*(m.sqrt+1)

lemma errorQuota_spec {m : ℕ} (hm : 64≤m) :
    0<errorQuota m ∧ 2*errorQuota m≤m ∧ 2*m≤errorQuota m*errorQuota m := by
  let s:=m.sqrt
  have hs : 8≤s := Nat.le_sqrt.mpr (by simpa using hm)
  have hle : s*s≤m := Nat.sqrt_le _
  have hlt : m<(s+1)*(s+1) := Nat.lt_succ_sqrt _
  unfold errorQuota
  change 0<2*(s+1) ∧ 2*(2*(s+1))≤m ∧ 2*m≤(2*(s+1))*(2*(s+1))
  refine ⟨by omega,?_,?_⟩
  · have hmul := Nat.mul_le_mul_right s hs
    nlinarith only [hs,hle,hmul]
  · nlinarith only [hlt]

theorem saturated_sqrt_bound {k m : ℕ} {p : ℝ} (hk : 1≤k) (hm : 64≤m)
    (hcap : m≤k+2) (hp : 2≤p) :
    ∃ C, maximumValue p k m=some C ∧
      ((m-errorQuota m:ℕ):ℝ)*unitRate m p≤C ∧
      C≤((m-1:ℕ):ℝ)*unitRate m p := by
  obtain ⟨h1,h2,h3⟩ := errorQuota_spec hm
  exact saturated_quantitative hk (by omega) hcap hp h1 h2 h3

/-- Explicit epsilon form: for every integer D≥1, if m≥64D², the
    normalized powered maximum is between 1-1/D and 1. Uniform in p≥2. -/
theorem saturated_normalized_bound {k m D : ℕ} {p : ℝ} (hk : 1≤k)
    (hD : 1≤D) (hm : 64*D^2≤m) (hcap : m≤k+2) (hp : 2≤p) :
    ∃ C, maximumValue p k m=some C ∧
      1-1/(D:ℝ)≤C/(((m-1:ℕ):ℝ)*unitRate m p) ∧
      C/(((m-1:ℕ):ℝ)*unitRate m p)≤1 := by
  have hd2 : 1≤D^2 := by nlinarith only [hD,Nat.zero_le D]
  have hm64 : 64≤m := by omega
  let s:=m.sqrt
  let q:=errorQuota m
  have hs : 8*D≤s := Nat.le_sqrt.mpr (by nlinarith only [hm])
  have hsm : s*s≤m := Nat.sqrt_le _
  have hq : q=2*(s+1) := rfl
  have hDq : D*q≤m-1 := by
    rw [hq]
    have h1 := Nat.mul_le_mul_right (s+1) hs
    have h2 : 8≤s := by omega
    have hh : 2*D*(s+1)+1≤s*s := by nlinarith only [h1,h2,hs,Nat.zero_le s]
    have h3 : D*(2*(s+1))=2*D*(s+1) := by ring
    rw [h3]
    omega
  obtain ⟨C,hC,hl,hu⟩ := saturated_sqrt_bound hk hm64 hcap hp
  let w:=unitRate m p
  have hw : 0<w := by
    unfold w unitRate F g
    exact Real.rpow_pos_of_pos (by
      have h : (64:ℝ)≤m := by exact_mod_cast hm64
      nlinarith) _
  have hden : 0<((m-1:ℕ):ℝ)*w := mul_pos (by exact_mod_cast (show 0<m-1 by omega)) hw
  refine ⟨C,hC,(le_div_iff₀ hden).mpr ?_,(div_le_iff₀ hden).mpr (by simpa using hu)⟩
  have hqle : q≤m := by have h := (errorQuota_spec hm64).2.1; change 2*q≤m at h; omega
  have hD0 : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hDqR : (D:ℝ)*q≤(m-1:ℕ) := by exact_mod_cast hDq
  have hqR : (q:ℝ)≤((m-1:ℕ):ℝ)/(D:ℝ) := (le_div_iff₀ hD0).mpr (by simpa [mul_comm] using hDqR)
  have hmass : (1-1/(D:ℝ))*((m-1:ℕ):ℝ)≤(m-q:ℕ) := by
    rw [Nat.cast_sub (show 1≤m by omega)] at hqR
    rw [Nat.cast_sub (show 1≤m by omega),Nat.cast_sub hqle]
    apply (mul_le_mul_iff_left₀ hD0).mp
    field_simp [ne_of_gt hD0]
    have h := (le_div_iff₀ hD0).mp hqR
    nlinarith only [h,hD0]
  have hmul := mul_le_mul_of_nonneg_right hmass hw.le
  calc
    (1-1/(D:ℝ))*(((m-1:ℕ):ℝ)*w) = ((1-1/(D:ℝ))*((m-1:ℕ):ℝ))*w := by ring
    _≤((m-q:ℕ):ℝ)*w := hmul
    _≤C := hl

#print axioms saturated_quantitative
#print axioms saturated_normalized_bound
end
end SparsePartition.RealPower
