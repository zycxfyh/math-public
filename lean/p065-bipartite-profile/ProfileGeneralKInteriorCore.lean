import ProfileGeneralKSmallGap
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace SparsePartition.RealPower
noncomputable section
open Set

def interiorWeight (k p t : ℝ) : ℝ := t*(k/t)^(1/p:ℝ)
def interiorEndpointWeight (k p : ℝ) : ℝ :=
  interiorWeight k p (k-1)+interiorWeight k p 2
def interiorQ (k α : ℝ) : ℝ :=
  (k^2-α)^2/((k^2-1)*(k-α))
def generalRoot (k p : ℝ) : ℝ := k^(1/p:ℝ)
def generalUnit (k p : ℝ) : ℝ := (k-generalRoot k p)/(k^2-generalRoot k p)

lemma generalK_positive_root_pow {x p : ℝ} (hx : 0≤x) (hp : 0<p) :
    (x^(1/p:ℝ))^p=x := by
  rw [←Real.rpow_mul hx,show (1/p)*p=1 by field_simp [hp.ne'],Real.rpow_one]

lemma interior_weight_power {k p t : ℝ} (hk : 0<k) (ht : 0<t) :
    interiorWeight k p t=k^(1/p:ℝ)*t^(1-1/p:ℝ) := by
  unfold interiorWeight
  rw [Real.div_rpow hk.le ht.le,Real.rpow_sub ht,Real.rpow_one]
  ring

/-- Concavity places the weakest two-orientation weight at (2,k−1). -/
lemma interior_weight_endpoint {k p s t : ℝ} (hk : 3<k) (hp : 1≤p)
    (hs : 2≤s) (hs' : s≤k-1) (ht : 2≤t) (ht' : t≤k-1) (hst : s+t=k+1) :
    interiorEndpointWeight k p≤ interiorWeight k p s+interiorWeight k p t := by
  let e := 1-1/p
  let a := (k-1-s)/(k-3)
  let b := (s-2)/(k-3)
  have hp0 : 0<p := by linarith
  have hk0 : 0<k := by linarith
  have hk3 : 0<k-3 := by linarith
  have ha : 0≤a := div_nonneg (by linarith) hk3.le
  have hb : 0≤b := div_nonneg (by linarith) hk3.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hk3.ne'] <;> ring
  have hS : a*2+b*(k-1)=s := by dsimp [a,b]; field_simp [hk3.ne'] <;> ring
  have hT : b*2+a*(k-1)=t := by
    have heq : (a*2+b*(k-1))+(b*2+a*(k-1))=(a+b)*(k+1) := by ring
    rw [hS,hab,one_mul] at heq
    linarith
  have he0 : 0≤e := by
    dsimp [e]
    have h : (1:ℝ)/p≤1 := (div_le_iff₀ hp0).mpr (by simpa using hp)
    linarith
  have he1 : e≤1 := by dsimp [e]; linarith [one_div_pos.mpr hp0]
  have hcc := (Real.concaveOn_rpow he0 he1).2
  have hCross : 2^e+(k-1)^e≤s^e+t^e := by
    have h1 := hcc (show (2:ℝ)∈Ici 0 by norm_num)
      (show k-1∈Ici (0:ℝ) by exact (show 0≤k-1 by linarith)) ha hb hab
    have h2 := hcc (show (2:ℝ)∈Ici 0 by norm_num)
      (show k-1∈Ici (0:ℝ) by exact (show 0≤k-1 by linarith)) hb ha (by linarith)
    simp only [smul_eq_mul] at h1 h2
    rw [hS] at h1
    rw [hT] at h2
    calc
      _ = (a+b)*(2:ℝ)^e+(a+b)*(k-1)^e := by rw [hab]; ring
      _ = (a*2^e+b*(k-1)^e)+(b*2^e+a*(k-1)^e) := by ring
      _ ≤ _ := add_le_add h1 h2
  unfold interiorEndpointWeight
  rw [interior_weight_power hk0 (by linarith : 0<k-1),
    interior_weight_power hk0 (by norm_num : 0<(2:ℝ)),
    interior_weight_power hk0 (by linarith : 0<s),
    interior_weight_power hk0 (by linarith : 0<t)]
  change k^(1/p:ℝ)*(k-1)^e+k^(1/p:ℝ)*2^e≤k^(1/p:ℝ)*s^e+k^(1/p:ℝ)*t^e
  calc
    _ = k^(1/p:ℝ)*(2^e+(k-1)^e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCross (by positivity)
    _ = _ := by ring

lemma interior_weighted_g {k s t x y : ℝ} (hs : 0≤s) (ht : 0≤t)
    (hk : 0<k+1) (hst : s+t=k+1) (hmass : s*x+t*y=1) :
    s*g 1 x+t*g 1 y≤k/(k+1) := by
  have hsq : 0≤s*t*(x-y)^2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
  have hId : (s+t)*(s*x^2+t*y^2)-(s*x+t*y)^2=s*t*(x-y)^2 := by ring
  rw [←hId,hst,hmass] at hsq
  have hG : s*g 1 x+t*g 1 y=1-(s*x^2+t*y^2) := by
    unfold g
    nlinarith only [hmass]
  apply (le_div_iff₀ hk).mpr
  rw [hG]
  nlinarith only [hsq]

/-- The actual scalar cap for both continuous feasible orientation scores.
The endpoint inequality is a separate theorem obligation (not an axiom). -/
theorem interior_cap_of_endpoint {k p s t x y W : ℝ} (hk : 3<k)
    (hp : 1≤p) (hs : 2≤s) (hs' : s≤k-1) (ht : 2≤t) (ht' : t≤k-1)
    (hst : s+t=k+1) (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1)
    (hmass : s*x+t*y=1) (hW : 0<W) (hW' : W≤ interiorEndpointWeight k p) :
    min (s*F 1 p x) (t*F 1 p y)≤k*(k/((k+1)*W))^p := by
  let lam := k/((k+1)*W)
  have hk0 : 0<k := by linarith
  have hp0 : 0<p := by linarith
  have hlam : 0<lam := by dsimp [lam]; positivity
  have hlamW : W*lam=k/(k+1) := by dsimp [lam]; field_simp [hW.ne',show k+1≠0 by linarith] <;> ring
  have hWE := hW'.trans (interior_weight_endpoint hk hp hs hs' ht ht' hst)
  have hg := interior_weighted_g (by linarith : 0≤s) (by linarith : 0≤t) (by linarith : 0<k+1) hst hmass
  change min (s*F 1 p x) (t*F 1 p y)≤k*lam^p
  by_contra! h
  have hS : k*lam^p<s*F 1 p x := h.trans_le (min_le_left _ _)
  have hT : k*lam^p<t*F 1 p y := h.trans_le (min_le_right _ _)
  have hraise (z u : ℝ) (hu : 0<u) (hz0 : 0≤z) (hz1 : z≤1)
      (hcost : k*lam^p<u*F 1 p z) :
      interiorWeight k p u*lam<u*g 1 z := by
    have hR : 0≤(k/u)^(1/p:ℝ) := Real.rpow_nonneg (div_nonneg hk0.le hu.le) _
    have hpow : u*((k/u)^(1/p:ℝ)*lam)^p=k*lam^p := by
      rw [Real.mul_rpow hR hlam.le,generalK_positive_root_pow (div_nonneg hk0.le hu.le) hp0]
      field_simp [hu.ne'] <;> ring
    have hstrict : ((k/u)^(1/p:ℝ)*lam)^p<(g 1 z)^p := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn hu.le
      rw [hpow] at hm
      exact (not_le_of_gt hcost) hm
    have hbase := (Real.rpow_lt_rpow_iff (mul_nonneg hR hlam.le)
      (g_nonneg_norm hz0 hz1) hp0).mp hstrict
    unfold interiorWeight
    calc
      _ = u*((k/u)^(1/p:ℝ)*lam) := by ring
      _ < _ := mul_lt_mul_of_pos_left hbase hu
  have h1 := hraise x s (by linarith) hx hx' hS
  have h2 := hraise y t (by linarith) hy hy' hT
  have h3 : (interiorWeight k p s+interiorWeight k p t)*lam<s*g 1 x+t*g 1 y := by
    rw [add_mul]; exact add_lt_add h1 h2
  have h4 := mul_le_mul_of_nonneg_right hWE hlam.le
  rw [hlamW] at h4
  exact (not_lt_of_ge hg) (h4.trans_lt h3)

/-- Exact rational part of the all-k gap for k≥8.
The cubic-root constraints are explicit, and verified in the later rpow bridge. -/
lemma interiorQ_large_bound {k α c : ℝ} (hk : 8≤k) (ha : 1<α)
    (hac : α≤c) (hc : 2≤c) (hck : c^3=k) :
    interiorQ k α-(k+1)≤(221/189:ℝ)*(α-1) := by
  have hδ : 0<α-1 := by linarith
  have hprod : 0≤(c-1)*(c-2)*(c+3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h6 : 6*(α-1)≤k-α := by nlinarith only [hprod,hac,hck]
  have hden : 0<k-α := by linarith
  have hsq : 64≤k^2 := by nlinarith [mul_nonneg (show 0≤k-8 by linarith) (show 0≤k+8 by linarith)]
  have hk2 : 0<k^2-1 := by linarith
  have hratio : (α-1)/(k-α)≤1/6 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hK : k^2/(k^2-1)≤64/63 := by
    apply (div_le_iff₀ hk2).mpr
    linarith
  have hR := mul_le_mul hK hratio (div_nonneg hδ.le hden.le) (by norm_num : (0:ℝ)≤64/63)
  have hE : interiorQ k α-(k+1)=(α-1)*(1+k^2/(k^2-1)*((α-1)/(k-α))) := by
    unfold interiorQ
    field_simp [hden.ne',hk2.ne'] <;> ring
  rw [hE]
  calc
    _ ≤ (α-1)*(221/189:ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hR]) hδ.le
    _ = _ := by ring

/-- Reuse the frozen four polynomial certificates without copying their coefficients. 
If t is the positive dth root of α and the two lower power bounds hold, 
the exact polynomial sign gives the required endpoint inequality. -/
lemma interiorQ_of_small_poly {k d b j : ℕ} {t α β γ : ℝ}
    (hk : 4≤k) (ha : α=t^d) (haK : α<(k:ℝ))
    (hβ : t^b≤β) (hγ : t^j≤γ)
    (hpoly : 0<smallInteriorGapPoly k d b j t) :
    interiorQ k α<((k:ℝ)-1)*β+2*γ := by
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  have hK : 0<(k:ℝ)^2-1 := by nlinarith
  have hA : 0<(k:ℝ)-α := by linarith
  have hF := mul_pos hK hA
  have hW := add_le_add (mul_le_mul_of_nonneg_left hβ (show 0≤(k:ℝ)-1 by linarith))
    (mul_le_mul_of_nonneg_left hγ (by norm_num : (0:ℝ)≤2))
  unfold smallInteriorGapPoly at hpoly
  rw [←ha] at hpoly
  have hM := mul_le_mul_of_nonneg_left hW hF.le
  unfold interiorQ
  apply (div_lt_iff₀ hF).mpr
  nlinarith only [hpoly,hM]

#print axioms interior_weight_endpoint
#print axioms interior_weighted_g
#print axioms interior_cap_of_endpoint
#print axioms interiorQ_large_bound
#print axioms interiorQ_of_small_poly
end
end SparsePartition.RealPower
